"""14-person symmetries after a sender's neighbourhood has been fixed.
The three colours within Z each give at least a bicoloured triangle.
The anchor order in W (and optionally Y) is never changed. Its outside
slots are filled by perfect matchings checked separately by stripes.py.
"""
from stripes import *
from more59 import missing
from balanced import base59

@lru_cache(None)
def little(n):
    # 2-colourings up to isomorphism, oriented on the first triangle.
    E=list(combinations(range(n),2));R=set()
    for word in product((0,1),repeat=len(E)):
        M=[[2]*n for _ in range(n)]
        for (i,j),c in zip(E,word):M[i][j]=M[j][i]=c
        if any(M[i][j]==M[j][k]==M[k][i]for i,j,k in combinations(range(n),3)):continue
        R.add(min(tuple(M[p[i]][p[j]]for i,j in E)for p in permutations(range(n))if M[p[0]][p[1]]==0 and M[p[0]][p[2]]==1))
    assert len(R)=={3:2,4:3,5:1}[n]
    return sorted(R)

def stableZ(complete):
    col=(0,1,3);allrows=[]
    for D in product((3,4,5),repeat=3):
        if sum(D)!=13:continue
        fixed=[];extras=[]
        top=41
        for i,(n,c)in enumerate(zip(D,col)):
            A=[32+3*i+j for j in range(3)]+list(range(top,top+n-3));top+=n-3
            fixed.extend((31,x,c)for x in A)
            a,b=[j for j in col if j!=c]
            fixed.extend(((A[0],A[1],a),(A[0],A[2],b)))
            E=list(combinations(A,2))
            opt=[[(x,y,(a,b)[e])for (x,y),e in zip(E,word) if (x,y)not in ((A[0],A[1]),(A[0],A[2]))]
                   for word in little(n)]
            shared=set(opt[0]).intersection(*map(set,opt))
            fixed.extend(sorted(shared))
            if complete:extras.append([[k for k in pat if k not in shared]for pat in opt])
        assert top==45
        for line in product(*extras):
            allrows.append(fixed+[z for s in line for z in s])
    assert len(allrows)==(33 if complete else 6)
    return allrows
def normZ(M,mode):
    # restrict to the union of the canonical words. retain a disjunction of
    # the remaining assignments if requested.
    A=stableZ('f'in mode)
    B={(x,y)for x,y,c in A[0]}
    for H in A:B&={(x,y)for x,y,c in H}
    for x,y in B:
        m=sum(1<<c for c in set(v for H in A for a,b,v in H if (x,y)==(a,b)))
        assert x<y
        M[x,y]=m&M.get((x,y),15)
        assert M[x,y]
    if 'z'in mode:return [[[(x,y,c)for x,y,c in H if M.get((x,y),15)!=(1<<c)]for H in A]]
    return []

@lru_cache(None)
def masks(k):
    path=Path('検査記録')/('十四人並べ方'+str(k)+'.txt')
    return [tuple(map(int,s.split()))for s in path.read_text().splitlines()]
def normW(M,T,r,col,start):
    B=section(make(T,2),support(T,2,r,col))
    k=len(B);assert k in (4,5)
    C=canon(k)
    repl=[0,-1,2,4-col]
    P=next(p for p in permutations(range(k)) if all(B[p[i]][p[j]]==repl[C[i][j]]for i,j in combinations(range(k),2)))
    V=masks(k);assert len(V)+k==14
    for i,row in enumerate(V):
        for j,m in enumerate(row):
            assert 0<m<=13 and not (m&2)
            a,b=start+P[j],start+k+i
            t=sum(1<<repl[d]for d in (0,2,3)if m>>d&1)
            assert (a,b)not in M
            M[a,b]=t

def entry(i,t,kind,mode):
    if kind=='four':
        X,Y,T,(r,p,q)=t
        buf=base59(i,t).splitlines()
        M={(a,b):m for a,b,m in (map(int,row.split())for row in buf[1:])}
    else:
        X,T,r,p=t
        Q=support(T,2,r,1)
        M=base(X,T,r,p,list(range(len(Q))))
        if 'w'in mode:normW(M,T,r,1,17)
    if 'w'in mode:normW(M,T,r,3,45)
    V=normZ(M,mode)
    return (f'{i} 59 {len(M)}\n'+''.join(f'{a} {b} {v}\n'for(a,b),v in sorted(M.items()))).encode()+pack(V)
if __name__=='__main__':
    assert __debug__
    P=argparse.ArgumentParser()
    P.add_argument('kind',choices=('four','P15','P16'))
    P.add_argument('mode')
    P.add_argument('out',type=Path)
    P.add_argument('--only',nargs='+',type=int,required=True)
    P.add_argument('--cap',type=int,default=650000)
    P.add_argument('--jobs',type=int,default=2)
    a=P.parse_args()
    L=list(missing()if a.kind=='four'else cases(int(a.kind[1:])))
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as out:
        exe=Path(d)/'run'
        subprocess.run(['clang++','-std=c++17','-O3','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        solve_batch(((i,entry(i,L[i],a.kind,a.mode))for i in a.only),[str(exe),str(a.cap)],a.jobs,out)
    print('verified',len(checked(a.out)),'of',len(a.only))
