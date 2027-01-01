"""P16 audit. Read labelled 14-tables and direct all ordered 5-cycles.
For the frame check use the full (unreduced) sets in coverage.py.
For the disjunctions check the rigid edges and both independent stars
directly on bytes of the instances presented to the solver."""
from coverage import col,sym,ways,list5,transforms
from audit_choices import parse
from contactAtlas import load,frames,entrypoints
from contacts import body
from collections import defaultdict
from itertools import combinations,permutations,product
from functools import lru_cache
from pathlib import Path
import argparse

def checkRows(rows):
    made=set()
    total=0
    P=tuple((i,j,0 if (j-i in (1,4))else 3)for i,j in combinations(range(5),2))
    data=Path('検査記録/14色名固定.txt').read_text().splitlines()
    assert len(data)==651
    for line in data:
        chars=line.split()[-1];assert len(chars)==91
        M=[[-1]*14 for _ in range(14)]
        for v,(u,w)in zip(chars,((u,w) for u in range(14)for w in range(u)),strict=True):
            M[u][w]=M[w][u]=(0,2,3)[int(v)]
        for S in combinations(range(14),5):
            if any(M[a][b]==2 for a,b in combinations(S,2)):continue
            for Q in permutations(S):
                if any(M[Q[i]][Q[j]]!=c for i,j,c in P):continue
                left=defaultdict(list)
                for a in set(range(14))-set(Q):
                    left[bytes(M[a][v]for v in Q)].append(a)
                h=b''.join(w*len(left[w]) for w in sorted(left))
                def candidates():
                    for perm in product(*(permutations(left[w]) for w in sorted(left))):
                        vertices=[a for l in perm for a in l]
                        yield bytes(M[a][b]for a,b in combinations(vertices,2))
                made.add(h+min(candidates()));total+=1
    assert made==set(rows)
    print('ordered placements',total,'labelled tables',len(made),flush=True)

@lru_cache(None)
def minHead(head,group):
    return min(b''.join(sorted(bytes(head[x+u]for u in g)for x in range(0,45,5)))for g in group)

def checkFrames(F,R):
    avail=[]
    for x,t in product('UT',repeat=2):
        T=col(t,2)
        assert set(p[0]for p in sym(t))==set(range(16))
        A,B=[tuple(u for u in range(16)if T[0][u]==c)for c in (0,1)]
        allP=ways(x,0,5)[list5(T,A)]
        seen=set()
        for f,(xx,tt,p,q,G)in enumerate(F):
            if (xx,tt)!=(x,t):continue
            assert p in allP and sorted(q)==list(range(5))
            cyc=tuple(B[q.index(i)]for i in range(5))
            assert all(T[u][v]==(0 if (j-i)in (1,4)else 3)
                       for (i,u),(j,v)in combinations(enumerate(cyc),2))
            stab=set()
            orbit=set()
            for h in sym(t):
                if h[0]!=0:continue
                s=tuple(p[A.index(h[a])]for a in A)
                H=transforms(x,s);orbit.update(H)
                if p in H:stab.add(tuple(cyc.index(h[u])for u in cyc))
            assert set(G)==stab and not seen&orbit
            seen.update(orbit)
            # Relabelling B and sorting the outside vertices cannot
            # leave the collection of all anchored tables. At least one
            # placement minimizes the first 45 symbols. Keep all its tails.
            I={j for j,w in enumerate(R)if w[:45]==minHead(w[:45],G)}
            avail.append((f,I))
        assert seen==allP
        print('covered X,T',x,t,len(seen),flush=True)
    assert len(avail)==len(F)
    return dict(avail)

@lru_cache(None)
def base(f):
    x,t,p,q,G=f
    M=col(t,2)
    D={}
    def put(u,v,m):
        assert u!=v and 0<=u<59 and 0<=v<59
        e=min(u,v),max(u,v)
        assert D.setdefault(e,m)==m
    for v in range(1,59):
        put(0,v,1 if v<=16 else 2 if v<=30 else 4 if v<=44 else 8)
    for u,v in combinations(range(16),2):put(u+1,v+1,1<<col(x,0)[u][v])
    R={0:0}
    for d,V in [(0,[1+i for i in p]),(1,[17+i for i in q]),(3,range(45,50))]:
        ids=[u for u in range(16)if M[0][u]==d]
        R.update(zip(ids,V,strict=True))
    assert len(R)==len(set(R.values()))==16
    for v in range(59):
        if v!=31:put(31,v,4 if v in R.values()else 11)
    for u,v in combinations(range(16),2):put(R[u],R[v],1<<M[u][v])
    return D

def checkStar(D,choices,start,stop,known,colours,anchor):
    initial=set(range(start,start+known))
    assert anchor in initial
    sizes=set()
    for choice in choices:
        used=set()
        def label(u,v):
            edge=(min(u,v),max(u,v))
            if edge in D:
                val=D[edge]
                if val.bit_count()==1:return val.bit_length()-1
                assert val & (1<<choice[edge])
            used.add(edge)
            return choice[edge]
        parts={c:[]for c in colours}
        for i in range(start,stop):
            if i!=anchor:parts[label(i,anchor)].append(i)
        for c,W in parts.items():
            assert len(initial.intersection(W))<=2
            assert len(W)<=5
            if len(W)<5:continue
            for u in W:
                L=[label(u,v)for v in W if v!=u]
                assert all(L.count(j)==2 for j in colours if j!=c)
        assert set(choice)==used
        sizes.add(tuple(map(len,parts.values())))
    assert sizes=={s for s in product(range(6),repeat=3)if sum(s)==13}

E=tuple([(u,v)for v in range(22,31)for u in range(17,22)]+list(combinations(range(22,31),2)))
def checkBody(j,f,I,R,anchor=0,mode='list'):
    data=body(j,f,I,R,anchor,mode)
    i,n,m=map(int,data.split(b'\n',1)[0].split());assert (i,n)==(j,59)
    prefix=b'\n'.join(data.split(b'\n',m+1)[:m+1])+b'\n'
    D=base(f).copy()
    V=[]
    for r,e in enumerate(E):
        assert e not in D
        D[e]=sum(1<<u for u in set(R[l][r]for l in I))
        if D[e].bit_count()>1:V.append(r)
    assert len(D)==m
    seen=set()
    for line in prefix.splitlines()[1:]:
        u,v,mask=map(int,line.split())
        assert D[u,v]==mask
        seen.add((u,v))
    assert seen==set(D)
    H=parse(data,prefix)
    checkStar(D,H[0],31,45,1,(0,1,3),31)
    checkStar(D,H[1],45,59,5,(0,1,2),45+anchor)
    if mode=='list'and len(I)>1:
        assert len(H)==3
        assert all(set(x)=={E[r]for r in V}for x in H[2])
        assert {bytes(x[E[r]]for r in V) for x in H[2]}=={bytes(R[l][r]for r in V)for l in I}
    else:assert len(H)==2
    return data
def main():
    p=argparse.ArgumentParser()
    p.add_argument('atlas',type=Path)
    p.add_argument('--level',type=int,default=3)
    p.add_argument('--anchor',type=int,default=0)
    p.add_argument('--skip-rows',action='store_true')
    a=p.parse_args()
    F=list(frames());R=load(a.atlas)
    if not a.skip_rows:checkRows(R)
    left=checkFrames(F,R)
    n=sum(map(len,left.values()))
    groups=entrypoints(R,a.level)
    for j,(f,H)in enumerate(groups):
        for h in H:left[f].remove(h)
        checkBody(j,F[f],H,R,a.anchor)
    assert all(not I for I in left.values())
    print('PASS frames',len(F),'placements',n,'groups',len(groups),'level',a.level,'anchor',a.anchor,flush=True)
if __name__=='__main__':
    assert __debug__
    main()
