"""Explicit permutations for the deletion of one of two equal colour orders.
A verifier of the saved permutations can run without the generator."""
from pathlib import Path
from itertools import combinations
import argparse

def tables():
    M={}
    for h in 'UT':
        a=Path(h+'.txt').read_text().splitlines()
        assert len(a)==16 and all(len(z)==16 for z in a)
        M[h]=[[int(v)+1 for v in z]for z in a]
    for i,row in enumerate(Path('検査記録/14色名固定.txt').read_text().splitlines()):
        a=[[4]*14 for _ in range(14)]
        s=row.split()[-1]
        assert len(s)==91
        for x in range(14):
            for y in range(x):
                a[x][y]=a[y][x]=(0,2,3)[int(s[x*(x-1)//2+y])]
        M[str(i)]=a
    assert len(M)==653
    for h,a in M.items():
        p={1,2,3}if h in ('U','T')else{0,2,3}
        for x in range(len(a)):
            assert a[x][x]==4
            for y in range(x):
                assert a[x][y]==a[y][x]in p
                for z in range(y):assert not a[x][y]==a[x][z]==a[y][z]
    return M
def make(M):
    from generate import extend
    from nearTypes import twins
    z=twins()
    for h,a in M.items():
        t=h if h in ('U','T')else str(z[int(h)])
        new=tuple(tuple((0,1,3,2,4)[c]for c in r)for r in a)
        f=next(extend(new,M[t]))
        yield h,t,f
def verify(M,source):
    D={}
    for line in source.read_text().splitlines():
        h,t,*q=line.split()
        assert h in M and t in M and h not in D
        A=M[h];B=M[t];p=list(map(int,q));D[h]=t
        assert len(A)==len(B)and sorted(p)==list(range(len(A)))
        for x in range(len(A)):
            for y in range(len(A)):
                assert B[p[x]][p[y]]==(0,1,3,2,4)[A[x][y]]
    assert D.keys()==M.keys() and D['U']=='U' and D['T']=='T'
    assert all(D[t]==h for h,t in D.items())
    Z=[(int(h),int(t))for h,t in D.items()if h not in ('U','T')]
    chosen=sorted(h for h,t in Z if h<=t)
    assert len(Z)==651 and len(chosen)==332
    return chosen
def main():
    p=argparse.ArgumentParser()
    p.add_argument('path',type=Path)
    p.add_argument('--new',action='store_true')
    p.add_argument('--ids',action='store_true')
    a=p.parse_args()
    M=tables()
    if a.new:
        with a.path.open('x')as f:
            for h,t,P in make(M):print(h,t,*P,file=f)
    z=verify(M,a.path)
    if a.ids:print(*z)
    else: print('PASS full tables 2, labelled 14-vertex tables 651, orbits',len(z),'rectangle tests',2*len(z))
if __name__=='__main__':
    assert __debug__
    main()
