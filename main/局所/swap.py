"""Canonical reverse order for equally sized groups of the same type."""
from proofs import cases
from shapes import *
from families60 import familyA,familyD

@lru_cache(None)
def recolor(T,i,j,pi):
    # pi maps old colors to new colors, i to j; preserve the omitted vertex
    assert pi[i]==j and sorted(pi)==list(range(4))
    A=make(T,i)
    B=make(T,j)
    C=tuple(tuple(4 if z==4 else pi[z]for z in row)for row in A)
    t=next(extend(C,B,[(15,15)] if order(T)==15 else []))
    assert all(C[x][y]==B[t[x]][t[y]]for x,y in combinations(range(order(T)),2))
    return t

@lru_cache(None)
def move(T,r,pi):
    h=recolor(T,2,2,pi)
    # Canonicalize the root using the first image in its orbit
    newroot=min(g[h[r]]for g in aut(T))
    return newroot,tuple(tuple(g[i]for i in h)for g in aut(T)if g[h[r]]==newroot)

def transform(T,r,blocks,pi):
    newroot,H=move(T,r,pi)
    result=[]
    for h in H:
        new=[]
        for j in (0,1):
            i=pi.index(j)
            label,word=blocks[i]
            rep=recolor(label,i,j,pi)
            F={h[x]:rep[y]for x,y in zip(support(T,2,r,i),word)}
            imgs=tuple(F[k]for k in support(T,2,newroot,j))
            new.append(representative(aut(label),imgs))
        result.append((newroot,*new))
    return min(result)

def reverse(t):
    X,Y,T,(r,p,q)=t
    if X!=Y:return t
    return X,Y,T,transform(T,r,{0:(X,p),1:(Y,q)},(1,0,2,3))
def allswaps(L):
    db={t:i for i,t in enumerate(L)}
    assert len(db)==len(L)
    A=[db[reverse(t)]for t in L]
    assert all(A[j]==i for i,j in enumerate(A))
    return A
def main():
    for label,m in [('61',cases),('A',familyA),('D',familyD)]:
        L=list(m());A=allswaps(L)
        print(label,len(A),'different',sum(j>i for i,j in enumerate(A)),'needed',sum(j>=i for i,j in enumerate(A)),flush=True)
        if label=='61':
            from batch import checked
            from pathlib import Path
            done=checked(Path('検査記録/61初回.tsv'))
            print('miss both',[(i,j)for i,j in enumerate(A)if i<=j and i not in done and j not in done])
if __name__=='__main__':main()
