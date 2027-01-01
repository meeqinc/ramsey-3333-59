"""Symmetry on 14 people when four or five specific people have already been labelled.
Only a new numbering of the other people is chosen, independently within each group."""
from twoblocks import *
import sys
def canon(k):
    return tuple(tuple(4 if i==j else 0 if abs(i-j) in (1,4) else 3 for j in range(k)) for i in range(k))

def produce(k,path):
    A=profile(canon(k),k)
    print(k,len(A),flush=True)
    with path.open('x')as f:
        print(len(A),k,14-k,file=f)
        for H in A:print(*(c for v in H for c in v),file=f)

def okay(Q,A):
    # Matching by a subset DP. Do the narrowest slot first.
    B=[sum(1<<j for j,w in enumerate(A)if all(b>>c&1 for b,c in zip(row,w,strict=True)))for row in Q]
    pool={0}
    for mask in sorted(B,key=int.bit_count):
        slot=[1<<j for j in range(len(Q))if mask>>j&1]
        pool={p|q for p in pool for q in slot if not p&q}
        if not pool:return False
    return True
def quickcheck(file,mask):
    M=[tuple(map(int,row.split()))for row in mask.read_text().splitlines()]
    with file.open()as f:
        n,d,m=map(int,next(f).split());assert m==len(M) and d+m==14
        assert all(len(v)==d for v in M)
        for i,s in enumerate(f):
            v=list(map(int,s.split()));assert len(v)==m*d
            assert okay(M,[v[j*d:j*d+d] for j in range(m)])
        assert i+1==n
    print('match',n,Counter(c.bit_count()for row in M for c in row))
if __name__=='__main__':
    if sys.argv[1]=='make':produce(int(sys.argv[2]),Path(sys.argv[3]))
    elif sys.argv[1]=='check':quickcheck(Path(sys.argv[2]),Path(sys.argv[3]))
