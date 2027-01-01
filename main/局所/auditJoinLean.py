"""Bijection between the Lean-originated keys and the SAT representatives.
Run from this directory. No import of the orbit-certificate generators.
Each lift keeps the T chart and the root; X and Y can be moved separately.
Manifest mode additionally checks all actual input bytes and case IDs.
"""
from functools import lru_cache
from pathlib import Path
from itertools import combinations
import sys, argparse, tempfile, subprocess
from hashlib import sha256
from collections import Counter
from join59 import TYPES,span,moves,M
from cut59record import table,classes,validate
ROOT=Path(__file__).resolve().parent

@lru_cache(None)
def projection(T,r,i,U,L,W):
    assert sorted(L)==list(span(T,r,i))
    assert len(set(W))==len(W)==len(L) and max(W)<15 and min(W)>=0
    assert len(L)in (4,5)
    for a,b in combinations(range(len(L)),2):
        assert M[T][L[a]][L[b]]==(1-i if b-a in (1,4)else 2)
        assert M[U][W[a]][W[b]]==(0 if b-a in (1,4)else 2)
    # Produce a SAT placement in support order, and retain a concrete map
    # from the Lean coordinates to those chosen in the SAT representative.
    Z=tuple(W[L.index(j)]for j in span(T,r,i))
    P,g=min((tuple(p[a]for a in Z),p)for p in moves(U,0))
    assert sorted(g)==list(range(15))
    assert all(M[U][g[a]][g[b]]==M[U][a][b]for a,b in combinations(range(15),2))
    assert all(g[a]==P[span(T,r,i).index(j)] for j,a in zip(L,W,strict=True))
    return P,g

def convert(line):
    b,e,a,d,X,Y,T,r,l,h,*data=map(int,line.split())
    assert b in (4,5) and sorted((l,h))==[b,5]
    assert set((X,Y,T))<={0,1} and 0<=r<15 and min(a,d)>=0
    assert e==64*X+32*Y+16*T+r
    X,Y,T=[TYPES[x]for x in (X,Y,T)]
    assert len(span(T,r,2))==9-b and len(data)==2*(l+h)
    A,u=projection(T,r,0,X,tuple(data[:l]),tuple(data[l:2*l]))
    B,v=projection(T,r,1,Y,tuple(data[2*l:2*l+h]),tuple(data[2*l+h:]))
    return b,(e,a,d),(X,Y,T,(r,A,B)),u,v

def proveMatch(source,manifest5=None,manifest4=None,out=None):
    buckets={5:{},4:{}}
    for line in source.read_text().splitlines():
        b,key,t,x,y=convert(line)
        assert key not in buckets[b]
        buckets[b][key]=(t,x,y)
    print('Lean output sha256',sha256(source.read_bytes()).hexdigest(),flush=True)
    rows=[]
    for b,manifest,size in ((5,manifest5,6558),(4,manifest4,16680)):
        T=table(str(b))
        ids=classes(str(b))
        keys=buckets[b]
        assert len(keys)==len(ids)==size
        rev={T[i]:i for i in ids}
        assert len(rev)==size
        digest=sha256()
        for (e,a,d),(t,x,y) in sorted(keys.items()):
            i=rev.pop(t)
            line=f'{b} {e} {a} {d} {i} '+''.join('%x'%k for k in x)+' '+''.join('%x'%k for k in y)+'\n'
            rows.append(line);digest.update(line.encode())
        assert not rev
        print('PASS',b,'bijection',size,'roots',len({e for e,a,d in keys}),
              'map sha256',digest.hexdigest(),flush=True)
        if manifest:
            D=validate(str(b),manifest)
            assert {i for mode,i in D}==ids
            print('PASS actual input labels match Lean representatives',b,len(D),flush=True)
    if out:
        with out.open('x')as f:f.writelines(rows)

def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('--from-lean',type=Path)
    p.add_argument('--five',type=Path)
    p.add_argument('--four',type=Path)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        f=a.from_lean
        if not f:
            f=Path(tmp)/'roots.txt'
            with f.open('wb')as out:
                subprocess.run(['lake','env','lean','--run','JoinExport.lean'],
                    cwd=ROOT.parent/'Lean',stdout=out,check=True)
        proveMatch(f,a.five,a.four,a.out)
if __name__=='__main__':main()
