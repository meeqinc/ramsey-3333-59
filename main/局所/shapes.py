from generate import extend
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
@lru_cache(None)
def template(t):
    return tuple(Path(t[0]+'.txt').read_text().splitlines())
def order(t):
    return 15 if '-' in t else 16
@lru_cache(None)
def aut(t):
    X=template(t)
    return tuple(extend(X,X,[(15,15)] if order(t)==15 else []))
@lru_cache(None)
def make(t,color):
    P=''.join(str(i)for i in range(4)if color!=i)
    return tuple(tuple(int(a)for a in row.translate(str.maketrans('0123',P+'4')))for row in template(t))
def representative(U,p):
    return min(tuple(g[i]for i in p)for g in U)
@lru_cache(None)
def maps(t,i,word):
    X=make(t,i)
    n=len(word)
    def gen(w):
        a=len(w)
        if a==n:
            yield w;return
        for b in range(order(t)):
            if b in w:continue
            if all(X[b][c]==word[a][z]for z,c in enumerate(w)):
                yield from gen(w+(b,))
    return sorted({representative(aut(t),p)for p in gen(())})
def section(X,U):return tuple(tuple(X[a][b]for b in U)for a in U)
def support(t,i,y,c):return tuple(b for b in range(order(t)) if make(t,i)[y][b]==c)
def marks(t,c):
    # position of root in the mark. Number of missing support vertices by group.
    seen=set()
    for p in range(order(t)):
        if p in seen:continue
        seen.update(g[p]for g in aut(t))
        yield p
def joins(X,Y,T,u=2):
    for r in marks(T,u):
        cols=[support(T,u,r,j) for j in (0,1)]
        gm=[g for g in aut(T)if g[r]==r]
        for a,b in product(*[maps(V,j,section(make(T,u),cols[j]))for j,V in enumerate((X,Y))]):
            def act(g,j,p,V):
                return representative(aut(V),tuple(p[cols[j].index(g[c])]for c in cols[j]))
            if any((act(g,0,a,X),act(g,1,b,Y))<(a,b)for g in gm):continue
            yield r,a,b
if __name__=='__main__':
    for X,Y in [('U','U'),('U','T'),('T','T'),('U-','T'),('T-','T'),('T-','T-')]:
        for T in ['U','T','U-','T-']:
            print(X,Y,T,len(list(joins(X,Y,T))))
