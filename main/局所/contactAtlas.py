"""Anchored Y for a full sender and solo receiver at n=59.
Coordinates on a pentagon are ordered along colour zero. For each
position of that pentagon we lexicographically order the outside nine
by their colours to it, breaking ties by the induced graph."""
from shapes import make,template,aut,support,section,maps,representative
from onefull import data
from sharedCycles import hole
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product,permutations,groupby
from pathlib import Path
import argparse
beyond=list(combinations(range(9),2))
def cycle(K,Q,c,a,b):
    p=[a,b]
    while len(p)<5:
        z,=(x for x in Q if x not in p and K[p[-1]][x]==c)
        p.append(z)
    assert K[p[-1]][p[0]]==c
    return tuple(p)
def anchored(K,p):
    S=[a for a in range(14)if a not in p]
    words={a:bytes(K[a][b]for b in p)for a in S}
    S.sort(key=words.get)
    head=b''.join(words[a]for a in S)
    def matrix(R):return bytes(K[R[i]][R[j]]for i,j in beyond)
    if len(set(words.values()))==9:
        return head+matrix(S)
    return head+min(matrix(sum(P,()))for P in product(*(permutations(list(G))for w,G in groupby(S,words.get))))
def circles(K):
    # K has colours 0,2,3. Every subset missing 2 induces a pentagon.
    for Q in hole(K,2):
        for a in Q:
            for b in Q:
                if K[a][b]==0:yield cycle(K,Q,0,a,b)
def generate():
    rows={}
    count=0
    for i,K in enumerate(data()):
        for p in circles(K):
            w=anchored(K,p);count+=1
            assert rows.setdefault(w,i)==i
    assert count==83360 and len(rows)==44035
    return sorted(rows)
def load(file):
    B=Path(file).read_bytes()
    assert len(B)==81*44035
    W=[B[z:z+81]for z in range(0,len(B),81)]
    assert W==sorted(set(W))
    return W
def frames():
    """T = N2(s) with r at zero. X = N0(r). Take first the orbit
    on T's colour-zero neighbours, then its stabilizer on the
    colour-one neighbours. The latter are numbered around a pentagon."""
    for t,x in product('UT',repeat=2):
        T=make(t,2);A=support(t,2,0,0);B=support(t,2,0,1)
        D=cycle(T,B,0,B[0],next(b for b in B if T[B[0]][b]==0))
        Q=tuple(D.index(u)for u in B)
        assert len(set(g[0]for g in aut(t)))==16
        H=[g for g in aut(t)if g[0]==0]
        for p in maps(x,0,section(T,A)):
            def act(g):
                return representative(aut(x),tuple(p[A.index(g[u])]for u in A))
            if any(act(g)<p for g in H): continue
            G=tuple(sorted({tuple(D.index(g[u])for u in D)for g in H if act(g)==p}))
            yield x,t,p,Q,G
def reduceHead(H,S):
    return all(H<=b''.join(sorted(bytes(H[i+a]for a in g)for i in range(0,45,5)))for g in S[1:])
@lru_cache(None)
def permitted(h,S):return reduceHead(h,S)
def frameRows(rowset,S):
    return [j for j,w in enumerate(rowset)if permitted(w[:45],S)]
def generateGroups(F,rows,k):
    # A reduced representative for the head suffices. Leave equivalent
    # tails separate when a nontrivial symmetry fixes the head.
    groups=defaultdict(list)
    for j in frameRows(rows,F[-1]):
        t=rows[j]
        key=b''.join(t[p:p+k]for p in range(0,45,5))
        groups[key].append(j)
    return [tuple(g)for g in groups.values()]
def entrypoints(rows,k):
    return [(i,q)for i,f in enumerate(frames())for q in generateGroups(f,rows,k)]
def stats(rows):
    print('rows',len(rows),'heads',len(set(w[:45]for w in rows)),flush=True)
    for i,F in enumerate(frames()):
        print(i,F[:4],'stab',len(F[-1]),'full',len(frameRows(rows,F[-1])),*[len(generateGroups(F,rows,k))for k in range(2,6)],flush=True)
    for k in (3,4,5):
        A=entrypoints(rows,k)
        print('prefix',k,len(A),sum(len(z)for f,z in A),sorted(Counter(len(z)for f,z in A).items())[:12],max(len(z)for f,z in A),flush=True)
if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser();p.add_argument('data',type=Path);p.add_argument('--regen',action='store_true')
    a=p.parse_args()
    if a.regen:
        L=generate()
        if a.data.exists():assert L==load(a.data)
        else:
            with a.data.open('xb')as f:f.write(b''.join(L))
    stats(load(a.data))
