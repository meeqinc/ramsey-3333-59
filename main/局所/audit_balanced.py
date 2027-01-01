"""All labelled domains in the 15/15/14/14 case. Construct directly
from the defining four lists, independently of mark.instance. Check the
13 remaining neighbours of the designated sender using audit_choices."""
from coverage import N,col
from itertools import combinations
from audit_choices import star,parse
from direct59 import source2
from more59 import missing
from hashlib import sha256

def check(i,t):
    X,Y,T,(r,p,q)=t
    assert N(X)==N(Y)==N(T)==15 and len(p)+len(q)==9
    A,B,D=col(X,0),col(Y,1),col(T,2)
    g={0:r}
    for c,vt in [(0,[x+1 for x in p]),(1,[y+16 for y in q]),(3,range(45,50))]:
        g.update(zip(vt,[v for v in range(15) if D[r][v]==c],strict=True))
    assert len(g)==15 and set(g.values())==set(range(15))
    h=source2('four',i,t,'balz')
    header,rem=h.split(b'\n',1)
    tag,n,m=map(int,header.split())
    assert tag==i and n==59
    hdr=rem.split(b'\n',m)
    M={(a,b):k for a,b,k in (map(int,x.split())for x in hdr[:-1])}
    assert len(M)==m
    for a,b in combinations(range(n),2):
        u=15
        if a==0:u&=1 if b<=15 else 2 if b<=30 else 4 if b<=44 else 8
        if 1<=a and b<=15:u&=1<<A[a-1][b-1]
        if 16<=a and b<=30:u&=1<<B[a-16][b-16]
        if 31 in (a,b):u&=4 if a+b-31 in g else 11
        if a in g and b in g:u&=1<<D[g[a]][g[b]]
        assert u and M.pop((a,b),15)==u
    assert not M
    return hdr[-1]

if __name__=='__main__':
    assert __debug__
    H=set()
    for i,t in enumerate(missing()):
        H.add(check(i,t))
    suffix,=H
    clauses,=parse(suffix,b'')
    assert star(list(range(31,45)),clauses)==6
    print('PASS domains',i+1,'labels 59, groups 15 15 14 14, sender 31')
    print('star patterns',len(clauses),'sha256',sha256(suffix).hexdigest())
