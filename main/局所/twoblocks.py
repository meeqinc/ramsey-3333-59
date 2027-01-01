"""59 vertices, receiver with a single high colour. Test compressing the
14-point groups by the words of their vertices on a short common support."""
from single59 import *
from collections import Counter
def supports(m,k):
    for P in independent(m,14,2,k):
        if k==4 and sum(m[x][y]==0 for x,y in combinations(P,2))!=3:continue
        yield P

@lru_cache(None)
def profile(pattern,d):
    k=len(pattern)
    U=set()
    for D in data():
        for P in supports(D,k):
            def visit(Q):
                r=len(Q)
                if r==d:
                    U.add(tuple(sorted(tuple(D[v][w]for w in Q)for v in range(14)if v not in P)))
                    return
                for x in P:
                    if x in Q:continue
                    if all(D[x][p]==pattern[r][j] for j,p in enumerate(Q)):
                        visit(Q+(x,))
            visit(())
    return sorted(U)

def bridge(T,r,c,d):
    F=support(T,2,r,c)
    A=section(make(T,2),F)
    m=4-c
    assert c in (1,3)
    Q=tuple(tuple(3 if w==m else w for w in row)for row in A)
    offset=17 if c==1 else 45
    return [[(offset+j,offset+len(F)+i,m if color==3 else color)for i,row in enumerate(H)for j,color in enumerate(row)] for H in profile(Q,d)]

def cases(size):
    for X,T in product('UT','UT'):
        T=T+('-'if size==15 else'')
        for r in marks(T,2):
            P=support(T,2,r,0)
            for p in maps(X,0,section(make(T,2),P)):
                yield X,T,r,p

def wordcase(i,t,d):
    X,T,r,p=t;Q=support(T,2,r,1)
    M=base(X,T,r,p,list(range(len(Q))))
    V=[[[(31+x,31+y,c)for x,y,c in F]for F in stars(14)]]
    if d:
        for c in (1,3):V.append(bridge(T,r,c,d))
    return (f'{i} 59 {len(M)}\n'+''.join(f'{a} {b} {v}\n'for(a,b),v in sorted(M.items()))).encode()+pack(V)
if __name__=='__main__':
    assert __debug__
    P=argparse.ArgumentParser()
    P.add_argument('size',type=int)
    P.add_argument('d',type=int)
    P.add_argument('out',type=Path)
    P.add_argument('--jobs',type=int,default=1)
    P.add_argument('--only',nargs='+',type=int)
    P.add_argument('--cap',type=int,default=900000)
    a=P.parse_args()
    L=list(cases(a.size))
    print('cases',len(L),flush=True)
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as out:
        exe=Path(d)/'run'
        subprocess.run(['clang++','-std=c++17','-O3','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        S=a.only if a.only else range(len(L))
        solve_batch(((i,wordcase(i,L[i],a.d))for i in S),[str(exe),str(a.cap)],a.jobs,out)
    print('verified',len(checked(a.out)),'of',len(S))
