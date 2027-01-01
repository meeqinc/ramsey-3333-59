"""Close the unsolved local rows by simultaneous compatibility at the same vertex.
This test uses the original colour tables and enumerates every relabelling needed.
No canonical-placement, reversal or orbit routines are called for the final test.
"""
from pathlib import Path
from itertools import product,combinations
from coverage import col
from generate import extend
from proofs import cases
from batch import checked
from complete61 import select

def certify_rows(primary,supplement):
    first=checked(primary)
    second=checked(supplement)
    assert all(0<=i<2550 for i in first)
    expected={i for i,w in select(primary)}
    assert set(second)<=expected
    direct=set(first)
    for i in range(2550):
        if i in first:continue
        keys={100*i+j for j in range(1 if i<272 else 14)}
        assert keys<=expected
        if keys<=set(second):direct.add(i)
    assert set(range(272))<=direct
    for name,R in [('initial',first),('additional',second)]:
        print(name,len(R),'conflicts, bytes, additions',*[sum(int(e.split()[j])for e in R.values())for j in [2,3,4]])
    remaining=sorted(set(range(2550))-direct)
    print('finished',len(direct),'unresolved',len(remaining),remaining)
    return remaining

def all_iso(A,B,pi,root=False):
    A=tuple(tuple(pi[k]if k>=0 else -1 for k in row)for row in A)
    out=list(extend(A,B,[(0,0)]if root else ()))
    assert len(out)>0
    for p in out:
        assert sorted(p)==list(range(len(B)))
        assert all(A[x][y]==B[p[x]][p[y]]for x,y in combinations(range(len(B)),2))
        if root:assert p[0]==0
    return out

S=col('T',2)
def nb(k):return [i for i,c in enumerate(S[0])if c==k]
def mappings(bad,a,b):
    # old roles 0 and 1 are played by a and b, respectively.
    pi=[a,b,2,4-a-b]
    assert set(pi)==set(range(4))
    ax=all_iso(col('T-',0),col('T-',a),pi)
    ay=all_iso(col('T-',1),col('T-',b),pi)
    st=all_iso(S,S,pi,True)
    out=set()
    for (p,q),u,v,w in product(bad,ax,ay,st):
        A={w[i]:u[x] for i,x in zip(nb(0),p,strict=True)}
        B={w[j]:v[y] for j,y in zip(nb(1),q,strict=True)}
        X=tuple(A[i]for i in nb(a))
        Y=tuple(B[j]for j in nb(b))
        assert len(set(X))==len(set(Y))==5
        out.add((X,Y))
    return out

def check_remaining(ids):
    L=list(cases())
    assert len(L)==2550
    assert all(L[i][:3]==('T-','T-','T') and L[i][3][0]==0 for i in ids)
    bad=[L[i][3][1:]for i in ids]
    R,V,W=[mappings(bad,a,b)for a,b in [(0,1),(1,3),(3,0)]]
    # E: every projection onto an ordered pair of groups must be one of the remaining rows.
    two={(p,q,w)for p,q in R for z,w in V if z==q}
    cycles=[(p,q,w)for p,q,w in two if (w,p)in W]
    print('three groups: projections',len(R),len(V),len(W),'paths',len(two),'cycles',len(cycles))
    assert not cycles
    # H: x=5 in group 0 and y=5 in group 1 must both be covered by i-neighbors.
    def rectangle(p,q):
        return {(x,y):S[i][j]for x,i in zip(p,nb(0),strict=True)for y,j in zip(q,nb(1),strict=True)}
    all_rect={tuple(sorted(rectangle(p,q).items()))for p,q in R}
    left=[dict(F)for F in sorted(all_rect) if any(x==5 for (x,y),c in F)]
    right=[dict(F)for F in sorted(all_rect) if any(y==5 for (x,y),c in F)]
    diff=[[sum(A[k]!=B[k]for k in A.keys()&B.keys())for B in right]for A in left]
    print('rectangles',len(all_rect),'cover x=5',len(left),'cover y=5',len(right),'mismatches',diff)
    assert all(t>0 for row in diff for t in row)
    print('PASS both reduced alternatives')

def main():
    import sys
    assert __debug__
    if len(sys.argv)==1:
        pri,su=map(Path,('検査記録/61初回.tsv','検査記録/61補充.tsv'))
    else:pri,su=map(Path,sys.argv[1:])
    check_remaining(certify_rows(pri,su))
if __name__=='__main__':main()
