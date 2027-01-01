from shapes import *
from mark import instance
from subprocess import run,check_output
from pathlib import Path
from functools import lru_cache
def groups():
    # Two largest groups not of the mark color, larger size first.
    for a,b in [(16,16),(16,15),(15,15)]:
        for u,v in product('UT',repeat=2):
            if a==b and u=='T'and v=='U':continue
            for t in 'UT':
                yield u+('-'if a==15 else''),v+('-'if b==15 else''),t
def cases():
    for X,Y,T in groups():
        for j in joins(X,Y,T):yield X,Y,T,j
def facts(t):
    X,Y,T,(r,p,q)=t
    a,b=order(X),order(Y)
    D=44-a-b # minimum size of either unselected block
    Z=1+a+b
    F=instance(X,Y,T,(r,p,q),D,61)
    V={(x,y):1<<c for(x,y),c in F.items()}
    for y in range(Z+2*D,61):V[0,y]=12
    assert all(V.get((Z,y))==4 for y in range(Z+D,Z+D+5))
    for x in range(61):
        if x==Z:continue
        w=min(x,Z),max(x,Z)
        if w not in V:V[w]=11
    return V
def inp(i,t):
    V=facts(t)
    return (f'{i} 61 {len(V)}\n'+''.join(f'{x} {y} {v}\n'for(x,y),v in V.items())).encode()
if __name__=='__main__':
    import sys
    L=list(cases())
    print('cases',len(L),file=sys.stderr)
    for i in sys.argv[1:]:
        sys.stdout.buffer.write(inp(int(i),L[int(i)]))
