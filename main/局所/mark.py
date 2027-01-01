from shapes import *
def instance(X,Y,T,join,m,n=61):
    # r=0, groups 0 and 1 fixed, group 2 contains the mark v.
    a,b=order(X),order(Y)
    size=[a,b,m,n-1-m-a-b]
    assert all(n-49<=s<=16 for s in size)
    X0,Y0,V,Z=1,1+a,1+a+b,1+a+b+m
    r,p,q=join
    def put(x,y,c):
        assert x!=y and 0<=x<n and 0<=y<n and 0<=c<4
        key=min(x,y),max(x,y)
        assert facts.setdefault(key,c)==c
    facts={}
    def add(t,i,F):
        for x,y in combinations(F,2):put(F[x],F[y],make(t,i)[x][y])
    for i,(s,u) in enumerate(zip(size,[X0,Y0,V,Z])):
        for j in range(u,u+s):put(0,j,i)
    add(X,0,{j:X0+j for j in range(a)})
    add(Y,1,{j:Y0+j for j in range(b)})
    F={r:0}
    for j,pairs in enumerate([p,q,(),range(5)]):
        for k,z in zip(support(T,2,r,j),pairs):F[k]=[X0,Y0,V,Z][j]+z
    assert len(F)==order(T)
    for t in F.values():put(V,t,2)
    add(T,2,F)
    return facts
def stream(X,Y,T,z=0,m=14,n=61):
    F=instance(X,Y,T,list(joins(X,Y,T))[z],int(m),int(n))
    print(n,len(F))
    for (x,y),c in F.items():print(x,y,c)
if __name__=='__main__':
    import sys
    X,Y,T,z,m,n=sys.argv[1:]
    stream(X,Y,T,int(z),int(m),int(n))
