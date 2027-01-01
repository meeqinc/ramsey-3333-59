"""Audit additional choices, independently of the normalisation in choices
and cut60. The base edge domains have separate exhaustive checks.
For each outside group reconstruct all labelled embeddings of its OLD
vertices (one or four/five), and check equality with a direct enumeration."""
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
from functools import lru_cache
from coverage import N,col,ways,sym,list5,transforms
from families60 import familyA,familyD,encoded
from generate import extend
from choices import problem
from cut60 import source
from lower import payload

def parse(buf,prefix):
    assert buf.startswith(prefix)
    data=iter(map(int,buf[len(prefix):].split()))
    out=[]
    for _ in range(next(data)):
        G=[]
        for _ in range(next(data)):
            M={}
            for _ in range(next(data)):
                x,y,c=next(data),next(data),next(data)
                assert x!=y and 0<=c<4
                p=min(x,y),max(x,y)
                assert p not in M
                M[p]=c
            assert M;G.append(M)
        assert G;out.append(G)
    assert next(data,None)==None
    return out

def pattern(t):
    T=t[2];S=col(T,2);r=t[3][0]
    B=[j for j,c in enumerate(S[r])if c==3]
    return list5(S,B)

@lru_cache(None)
def expected(c,k,P):
    size=len(P)
    T=[a+('-'if k==15 else'')for a in 'UT']
    if c==2:
        assert size==1
        return {(a,(i,))for a in T for i in range(k)}
    assert c==3 and k in (15,16)
    return {(a,t)for a in T for t in ways(a,3,size)[P]}

@lru_cache(None)
def orbit(c,n,B,h):
    for a in ('U','T'):
        t=a+('-'if n==15 else'')
        K=col(t,c)
        g=next(extend(B,K),None)
        if g is None:continue
        assert sorted(g)==list(range(n)) and list5(K,g)==B
        return {(t,w)for w in transforms(t,tuple(g[:h]))}
    raise AssertionError('extra group is not an admissible template')

def explicit(V,c,P,clauses):
    n=len(V)
    assert n in (15,16) and V[0]==min(V)
    goal=expected(c,n,P)
    covered=set()
    for M in clauses:
        assert len(M)==n*(n-1)//2
        A=tuple(tuple(-1 if x==y else M[min(x,y),max(x,y)] for y in V)for x in V)
        assert list5(A,range(len(P)))==P
        covered.update(orbit(c,n,A,len(P)))
    assert covered==goal
    return len(goal)

@lru_cache(None)
def pentagons():
    pairs=list(combinations(range(5),2))
    ok=set()
    for vals in product((0,1),repeat=10):
        M=dict(zip(pairs,vals))
        if all(len({M[i,j],M[i,k],M[j,k]})>1 for i,j,k in combinations(range(5),3)):ok.add(vals)
    assert len(ok)==12
    return ok

def star(V,clauses):
    seen=set();tri=[0,1,3]
    for M in clauses:
        B={c:[]for c in tri}
        for y in V[1:]:B[M.pop((V[0],y))].append(y)
        sizes=tuple(len(B[c])for c in tri)
        seen.add(sizes)
        for c in tri:
            L=B[c]
            if len(L)!=5:continue
            rest=[d for d in tri if c!=d]
            v=tuple(rest.index(M.pop((min(x,y),max(x,y))))for x,y in combinations(L,2))
            assert v in pentagons()
            # all 12 labelled solutions must appear after relabelling
            C={a:y for a,y in zip(combinations(range(5),2),v)}
            assert {tuple(C[min(a,b),max(a,b)] for a,b in combinations(p,2))
              for p in permutations(range(5))}==pentagons()
        assert not M
    assert seen=={t for t in product(range(6),repeat=3)if sum(t)==len(V)-1}
    return len(seen)

def audit_D(i,t):
    pre=encoded(i,t,'D')
    D,F=parse(problem(i,t,'onlyD'),pre),parse(problem(i,t,'onlyF'),pre)
    assert len(D)==2 and len(F)==1
    assert parse(problem(i,t,'both'),pre)==[D[0]+F[0],D[1]+[{(0,59):2}]]
    assert parse(problem(i,t,'third'),pre)==[D[0]+F[0]]
    for L,c in [(D[0],3),(F[0],2)]:
        for M in L:assert M.pop((0,59))==c
    w=explicit(list(range(45,60)),3,pattern(t),D[0])
    z=explicit(list(range(31,45))+[59],2,((-1,),),F[0])
    s=star(list(range(31,45)),D[1])
    return w,z,s

def audit_A(i,t,mode,n=60):
    a,b=map(N,t[:2]);s=a+b+1
    k=n-s-16
    pre=encoded(i,t,'A')if n==60 else payload(i,t,n)
    C=parse(source(n,i,t,mode),pre)
    assert len(C)==(2 if 'third'in mode else 1)
    E=s+2*k
    J=[defaultdict(list) for _ in C]
    for q,G in enumerate(C):
        for M in G:
            tail=[M.pop((0,u))for u in range(E,n)]
            assert set(tail)<={2,3}and sorted(tail)==tail
            J[q][k+tail.count(2)].append(M)
    # Enumerate possible sizes directly using total degree.
    lengths={z for z in range(17)if 0<=n-s-z<=16}
    if 'cut'in mode:lengths={z for z in lengths if z<=14}
    if 'high'in mode:lengths={z for z in lengths if z>=15}
    if 'flat'in mode:
        assert a==b==15 and n==60
        lengths&={14}
    if 'rank'in mode:lengths={z for z in lengths if n-s-z<=b}
    assert lengths and all(set(q)==lengths for q in J)
    full=small=other=0
    for size in lengths:
        Z=list(range(s,s+k))+list(range(E,E+size-k))
        W=list(range(s+k,E))+list(range(E+size-k,n))
        assert len(Z)==size and len(W)+size+s==n
        if size>=15 and 'two'in mode:
            full+=explicit(Z,2,((-1,),),J[0][size])
        elif 'sort'in mode:small+=star(Z,J[0][size])
        else:assert J[0][size]==[{}]
        if 'third'in mode:
            if len(W)>=15:other+=explicit(W,3,pattern(t),J[1][size])
            else:assert J[1][size]==[{}]
    return full,small,other

def sample(types):
    # The extra options depend only on these parameters. The body of
    # lists and wellformed does not access p,q; it only checks lengths.
    res={}
    for i,t in enumerate(types):
        key=(N(t[0]),N(t[1]),t[2],t[3][0])
        res.setdefault(key,(i,t))
    return res.values()

def run():
    G=list(sample(familyD()))
    U=Counter(audit_D(i,t)for i,t in G)
    print('D,F',len(G),'(W embeddings,Z embeddings,star sizes)',sorted(U.items()),flush=True)
    A=list(sample(familyA()))
    for mode in ('sort','sorttwothird','cutsorttwothird','flatsortthird'):
        L=[(i,t)for i,t in A if 'flat'not in mode or N(t[0])==15]
        V=[audit_A(i,t,mode)for i,t in L]
        print('A',mode,'distinct indices',len(L),'(Z embeddings,star sizes,W embeddings)',tuple(map(sum,zip(*V))),flush=True)
    print('PASS')
if __name__=='__main__':
    assert __debug__
    run()
