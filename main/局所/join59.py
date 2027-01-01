"""Direct audit of Join.Covers 4 and 5 using the two Lean constants.
The generators supply *only* the proposed representative list.
Every action takes new coordinates to old ones (Join.Same or Join.Swap).
The old side includes both orders of X,Y even when their types differ.
"""
import argparse,re
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from array import array

HERE=Path(__file__).resolve().parent
V=range(15)
TYPES=('U-','T-')
pal=((0,1,2,3),(1,0,2,3))

def chart(label):
    text=(HERE.parent/'Lean'/'SixteenTree.lean').read_text()
    a=int(re.search('def '+label[0]+' : Nat := (0x[0-9a-f]+)',text).group(1),16)
    A=tuple(tuple((a>>(32*i+2*j))&3 for j in range(16)) for i in range(16))
    assert [''.join(map(str,s))for s in A]==(HERE/(label[0]+'.txt')).read_text().splitlines()
    assert all(A[i][j]==A[j][i] and (A[i][j]==3)==(i==j)for i in V for j in V)
    return A

M={t:chart(t)for t in TYPES}

@lru_cache(None)
def moves(t,swap):
    # Domain permutation z.  Verify Change.colours on all ordered pairs.
    out=[]
    A=M[t];sigma=pal[swap]
    def visit(seq):
        n=len(seq)
        if n==15:
            assert sorted(seq)==list(V)
            assert all(sigma[A[seq[i]][seq[j]]]==A[i][j]for i in V for j in V if i!=j)
            out.append(seq);return
        for a in V:
            if a not in seq and all(sigma[A[a][v]]==A[n][i]for i,v in enumerate(seq)):
                visit(seq+(a,))
    visit(())
    assert out
    return tuple(out)

@lru_cache(None)
def span(t,r,j):
    return tuple(i for i in V if i!=r and M[t][r][i]==j)

@lru_cache(None)
def ways(t,r,j,u):
    # Every injection satisfying the two-colour agreement in Compatible.
    L=span(t,r,j); A=M[t]; B=M[u]
    Q={(1-j,0),(2,2)}
    words={}
    def go(seq):
        n=len(seq)
        if n==len(L):
            assert all((A[a][b],B[seq[x]][seq[y]])in Q for x,a in enumerate(L)
                       for y,b in enumerate(L) if x!=y)
            words[seq]=len(words);return
        for v in V:
            if v not in seq and all((A[L[n]][L[i]],B[v][w])in Q for i,w in enumerate(seq)):
                go(seq+(v,))
    go(())
    return words

@lru_cache(None)
def reorder(t,r,j,u,z,swap):
    cur=span(t,r,j)
    # z takes the full new support exactly onto the old one.
    dest=tuple(z[a]for a in cur); old=span(t,z[r],j^swap)
    assert sorted(dest)==list(old)
    return tuple(dest.index(a)for a in old)

@lru_cache(None)
def images(u,a,p):
    R=[]
    for h in moves(u,0):
        word=tuple(h[a[j]]for j in p)
        R.append(word)
    return tuple(R)

def targets(b,manifest,alt):
    from cut59record import table,classes,name,revshort,revD
    T=table(str(b))
    if manifest:
        from cut59record import validate
        S=validate(str(b),manifest)
        chosen=[k for mode,k in S]
    else:
        chosen=sorted(classes(str(b)))
        if alt:
            rev=revshort() if b==4 else revD()
            chosen=[rev[j] for j in chosen]
    assert len(chosen)==(16680 if b==4 else 6558)
    assert len({name(str(b),k) for k in chosen})==len(chosen)
    return {k:T[k]for k in sorted(chosen)}

def code(X,Y,T,root,l,h):
    n=(4*(X!='U-')+2*(Y!='U-')+(T!='U-'))*16+root
    for i in l+h:n=16*n+i
    return n

def check(b,manifest=None,alt=False):
    selected=targets(b,manifest,alt)
    db={}
    for X,Y,T in product(TYPES,repeat=3):
        for r in V:
            a,e,d=(len(span(T,r,j))for j in range(3))
            if not (sorted((a,e))==[b,5] and d+b==9):continue
            # Each raw position has an identifier within this product.
            l,h=ways(T,r,0,X),ways(T,r,1,Y)
            db[X,Y,T,r]=l,h,array('i',[-1])*(len(l)*len(h))
    n=sum(len(a)for l,h,a in db.values())
    print('kind',b,'representatives',len(selected),'raw products',len(db),'ordered pairs',n,flush=True)
    distribution=Counter();seen=0
    def fill(X,Y,T,r,A,B,k,swap):
        nonlocal seen
        left,right,row=db[X,Y,T,r]
        # The dictionary lookup below checks the two overlap constraints anew.
        li=[left[a]*len(right)for a in A];ri=[right[b]for b in B]
        for i in li:
            for j in ri:
                v=i+j
                if row[v]==-1:
                    row[v]=k;seen+=1
                    distribution[swap]+=1
                else:assert row[v]==k
    for k,(X,Y,T,(r,a,d)) in selected.items():
        l,h,_=db[X,Y,T,r]
        assert a in l and d in h
        for swap in (0,1):
            for z in moves(T,swap):
                A=images(X,a,reorder(T,r,0,X,z,swap))
                B=images(Y,d,reorder(T,r,1,Y,z,swap))
                if swap:fill(Y,X,T,z[r],B,A,k,1)
                else:fill(X,Y,T,z[r],A,B,k,0)
    assert seen==n
    used=Counter()
    digest=sha256()
    for key,(l,h,row)in sorted(db.items()):
        assert -1 not in row
        used.update(row)
        digest.update(repr(key).encode())
        for W in (l,h):
            for word in W:digest.update(bytes(word))
        # Each entry is the index of the representative, not an enumeration id.
        assert row.itemsize==4
        import sys
        if sys.byteorder!='little':row.byteswap()
        digest.update(row.tobytes())
    assert used.keys()==selected.keys()
    reps={k:code(X,Y,T,*triple)for k,(X,Y,T,triple)in selected.items()}
    sizes=Counter()
    for (X,Y,T,r),(l,h,row)in db.items():
        for k,(a,d) in zip(row,product(l,h),strict=True):
            ord_=code(X,Y,T,r,a,d)
            if ord_==reps[k]:
                assert selected[k]==(X,Y,T,(r,a,d))
                sizes['equal']+=1
            elif ord_>reps[k]:sizes['lower']+=1
            else:sizes['higher']+=1
    assert sizes['equal']==len(selected)
    if not alt and not manifest:assert sizes['higher']==0,sizes
    print('score of target vs. old',sorted(sizes.items()),flush=True)
    print('PASS',b,'same',distribution[0],'swap',distribution[1],
          'fibres',sorted(Counter(used.values()).items()),'sha256',digest.hexdigest(),flush=True)

def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('b',type=int,nargs='*')
    p.add_argument('--manifest',type=Path)
    p.add_argument('--alternate',action='store_true')
    a=p.parse_args()
    if a.manifest:assert len(a.b)==1 and not a.alternate
    for t in TYPES:
        print(t,'ordinary',len(moves(t,0)),'exchange',len(moves(t,1)),flush=True)
    for b in a.b or (5,4):
        assert b in (4,5)
        check(b,a.manifest,a.alternate)
if __name__=='__main__':main()
