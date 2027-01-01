"""The two colors common to both sides. Fixed X (size 16 or 15) and Y (15)."""
from shapes import *
import sys
class CNF:
    def __init__(self):
        self.vars=0;self.rows=[]
    def new(self):
        self.vars+=1;return self.vars
    def add(self,*cl):
        assert len(cl)>=2
        self.rows.append(' '.join(map(str,cl))+' 0\n')
    def atmost(self,V,k):
        # if k+1 positions held, their clause would be false
        for J in combinations(V,k+1): self.add(*[-j for j in J])
    def output(self):
        print('p cnf',self.vars,len(self.rows))
        sys.stdout.writelines(self.rows)
def compatible(P,C,skip):
    # All positions of a single color neighborhood with a specified five-point part.
    p=section(P,C)
    V=[]
    for t in 'UT':
        K=make(t,skip)
        for path in maps(t,skip,p):
            outside=[i for i in range(16)if i not in path]
            outside.sort(key=lambda i:tuple(j for j,u in enumerate(path)if K[i][u]==1-skip))
            V.append((tuple(tuple(K[i][a]for a in path) for i in outside),section(K,outside)))
    return V
def guardtypes(P,n,b):
    for d in (4,5):
        for S in combinations(range(n),d):
            if any(P[x][y]==b for x,y in combinations(S,2)):continue
            c=2
            degrees=sorted(sum(P[x][y]==c for y in S)for x in S)
            if degrees==([1,1,2,2]if d==4 else [2]*5):
                yield S
def produce(X,Y,mode=0,limit=5):
    cn=CNF()
    E=[[[cn.new()for c in range(4)] for y in range(order(Y))]for x in range(order(X))]
    for row in E:
        for edge in row:
            cn.add(*edge)
            for p,q in combinations(edge,2):cn.add(-p,-q)
    for b,src,dst in [(0,X,Y),(1,Y,X)]:
        M,N=make(src,b),make(dst,1-b);m,n=order(src),order(dst)
        def e(i,j,c):return (E[i][j]if b==0 else E[j][i])[c]
        sets=list(guardtypes(N,n,b));short=[]
        for t in range(m):
            for i,j in combinations(range(n),2):
                c=N[i][j];cn.add(-e(t,i,c),-e(t,j,c))
            bit=cn.new();short.append(bit)
            sel=[]
            for S in sets:
                g=cn.new();sel.append(g)
                cn.add(-g,bit if len(S)==4 else -bit)
                for j in range(n):cn.add(-g,e(t,j,b) if j in S else -e(t,j,b))
            cn.add(*sel)
            # opposite neighborhood of t currently missing 1-b
            W=support(src,b,t,1-b)
            if len(W)<5 and mode==0:continue
            tables=compatible(M,W,1-b)
            assert len(tables)==(6 if len(W)==5 else 7)
            width=16-len(W)
            choose=[cn.new()for _ in tables];cn.add(*choose)
            member=[[cn.new()for k in range(width)]for i in range(n)]
            for i in range(n):
                v=e(t,i,1-b);cn.add(-v,*member[i])
                for l in member[i]:cn.add(-l,v)
                for k,L in enumerate(member[i]):
                    for u,p in enumerate(W):
                        possible=[a[k][u]for a,h in tables]
                        if len(set(possible))==1:cn.add(-L,e(p,i,possible[0]))
                        else:
                            for a,c in zip(choose,possible):cn.add(-a,-L,e(p,i,c))
            for i,j in combinations(range(n),2):
                c=N[i][j]
                for k,l in product(range(width),repeat=2):
                    bad=[a for a,(_,Q)in zip(choose,tables)if Q[k][l]!=c]
                    u,v=member[i][k],member[j][l]
                    if len(bad)==len(choose):cn.add(-u,-v)
                    else:
                        for a in bad:cn.add(-a,-u,-v)
        if b==1 and limit<n:cn.atmost(short,limit)
    return cn
if __name__=='__main__':produce(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:])).output()
