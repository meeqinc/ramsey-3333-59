"""Compare Marked.At, on its actual Lean destination labels, against
the selected input records for S,E,S+,E+ and X. No reliance on the
Python program that proposed the routes to those labels."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import combinations
import argparse,subprocess,tempfile
from evidence59 import archive,logs
from cut59record import table,validate
from join59 import M
from shapes import template
LEANDIR=Path(__file__).resolve().parent.parent/'Lean'
def symbol(n,t):
    assert n in (15,16) and t in (0,1)
    return 'UT'[t]+('-'if n==15 else '')
def arm(t,r,u,j,A,B):
    n=15 if u.endswith('-')else 16
    d=15 if t.endswith('-')else 16
    assert 0<=r<d
    Z=template(t);X=template(u)
    assert tuple(a for a in range(d)if Z[r][a]==str(j))==tuple(A)
    assert len(A)==len(B)==len(set(B)) and len(A)in (4,5)
    assert all(0<=b<n for b in B)
    for i,k in combinations(range(len(B)),2):
        c=int(Z[A[i]][A[k]])
        assert c in (1-j,2)
        assert int(X[B[i]][B[k]])==(0 if c!=2 else 2)
def compare(source,rebuild=True):
    for label in ('U-','T-'):
        assert all(M[label][a][b]==int(template(label)[a][b])for a in range(16)for b in range(16))
    T=table('S')
    used=Counter();targets={x:set()for x in 'SEX'}
    total=0
    for line in source.read_text().splitlines():
        h,k,x,y,t,i,j,q,r,l,d,*U=map(int,line.split())
        assert h==total and 0<=k<len(T)
        total+=1
        assert len(U)==2*(l+d) and 15<=y<=x<=16
        X,Y,Z=symbol(x,i),symbol(y,j),symbol(t,q)
        A,P,B,Q=U[:l],U[l:2*l],U[2*l:2*l+d],U[2*l+d:]
        arm(Z,r,X,0,A,P);arm(Z,r,Y,1,B,Q)
        assert T[k]==(X,Y,Z,(r,tuple(P),tuple(Q)))
        f='X'if t==15 else 'S'if x==16 else 'E'
        assert (h<1596)==(t==16) and (t!=15 or x==16)
        assert k not in targets[f]
        targets[f].add(k);used[f]+=1
    assert total==5918 and used=={'S':265,'E':1331,'X':4322}
    assert len(set.union(*targets.values()))==total
    print('Lean output sha256',sha256(source.read_bytes()).hexdigest(),flush=True)
    print('PASS all 5918 target labels and ordered overlaps',sorted(used.items()),flush=True)
    for f in ('S','E','S+','E+','X'):
        file=archive(logs[f])
        ids=[int(s.split()[3])for s in file.read_text().splitlines()]
        assert len(ids)==len(set(ids)) and set(ids)==targets[f[0]]
        if rebuild:validate(f,file)
        print('PASS exact manifest labels',f,len(ids),flush=True)
if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser();p.add_argument('--from-lean',type=Path);p.add_argument('--labels-only',action='store_true')
    a=p.parse_args()
    with tempfile.TemporaryDirectory()as tmp:
        file=a.from_lean
        if not file:
            file=Path(tmp)/'ordered.txt'
            with file.open('xb')as out:
                subprocess.run(['lake','env','lean','--run','MarkedExport.lean'],cwd=LEANDIR,stdout=out,check=True)
        compare(file,not a.labels_only)
