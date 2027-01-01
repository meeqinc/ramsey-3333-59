"""Case generation for the two marked families on 60 vertices."""
from proofs import groups,instance,joins,support,order
from itertools import product
from collections import Counter
def familyA():
    for X,Y,t in groups():
        for T in (t,t+'-') if order(X)==16 else (t,):
            for slot in joins(X,Y,T):yield X,Y,T,slot
def familyD():
    # D and F. Two unmarked groups of size 15 share five positions each with the mark.
    # Of the other three groups, choose the two with support size 5.
    for X,Y,T in product(('U-','T-'),repeat=3):
        if X[0]<Y[0]:continue
        for slot in joins(X,Y,T):
            if len(slot[1])==len(slot[2])==5:yield X,Y,T,slot
def formula(t,kind):
    X,Y,T,(r,p,q)=t
    a,b=order(X),order(Y)
    lo=43-a-b if kind=='A' else 14
    v=1+a+b
    F=instance(X,Y,T,(r,p,q),lo,60)
    M={(x,y):1<<c for(x,y),c in F.items()}
    if kind=='D':
        V_last=59
        M[0,V_last]=12
    if kind=='A':
        for y in range(v+2*lo,60):M[0,y]=12
    assert sum(1 for e in M if v in e and M[e]==4)==order(T)
    for x in range(60):
        if x==v:continue
        e=min(x,v),max(x,v)
        if e not in M:M[e]=11
    return M
def encoded(i,t,k):
    V=formula(t,k)
    return (f'{i} 60 {len(V)}\n'+''.join(f'{x} {y} {m}\n'for(x,y),m in V.items())).encode()
if __name__=='__main__':
    import sys
    for kind,f in [('A',familyA),('D',familyD)]:
        L=list(f())
        print(kind,len(L),Counter(t[:3]for t in L),file=sys.stderr)
        seen=set()
        for i,t in enumerate(L):
            if t[:3] not in seen:
                print(i,t[:3],file=sys.stderr)
                seen.add(t[:3])
            if kind+str(i) in sys.argv[1:]:sys.stdout.buffer.write(encoded(i,t,kind))
