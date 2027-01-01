"""Balanced low at a receiver: X=Y=15, Z=W=14 at n=59.
S=15 or 16. Optional normalisations for the two small groups."""
from shapes import *
from mark import instance
from cut60 import stars
from choices import pack
from batch import solve_batch,checked
from orderproof import gen
from pathlib import Path
import subprocess,tempfile,argparse

def base59(i,t):
    X,Y,T,(r,p,q)=t
    assert order(X)==order(Y)==15
    F=instance(X,Y,T,(r,p,q),14,59)
    D={k:1<<v for k,v in F.items()}
    for x in range(59):
        if x!=31:D.setdefault((min(x,31),max(x,31)),11)
    return (f'{i} 59 {len(D)}\n'+''.join(f'{a} {b} {m}\n'for(a,b),m in D.items())).encode()

@lru_cache(None)
def wordsW(T,r,d):
    from twoblocks import profile
    J=support(T,2,r,3)
    assert len(J)==5
    B=section(make(T,2),J)
    canonical=tuple(tuple(4 if i==j else 0 if (i-j)%5 in (1,4)else 3 for j in range(5))for i in range(5))
    p=next(p for p in permutations(range(5))if all(B[p[i]][p[j]]==(1 if canonical[i][j]==3 else canonical[i][j]) for i,j in combinations(range(5),2)))
    return [[(45+p[j],50+i,1 if c==3 else c) for i,v in enumerate(H)for j,c in enumerate(v)]for H in profile(canonical,d)]

@lru_cache(None)
def extras(T,r,mode):
    V=[]
    if 'z'in mode:V.append([[(31+x,31+y,c)for x,y,c in F]for F in stars(14)])
    if 'w'in mode:
        d=2 if '2'in mode else 3 if '3'in mode else 1
        V.append(wordsW(T,r,d))
    return pack(V)
def payload59(i,t,mode):
    return base59(i,t)+extras(t[2],t[3][0],mode)

def main():
    assert __debug__
    a=argparse.ArgumentParser()
    a.add_argument('kind',choices=['four','A','five'])
    a.add_argument('mode')
    a.add_argument('out',type=Path)
    a.add_argument('--cap',type=int,default=700000)
    a.add_argument('--only',type=int,nargs='+',required=True)
    a.add_argument('--jobs',type=int,default=2)
    p=a.parse_args()
    L=gen(p.kind)
    with tempfile.TemporaryDirectory()as d,p.out.open('x')as out:
        exe=Path(d)/'run'
        subprocess.run(['clang++','-O3','-Wall','-std=c++17','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        solve_batch(((i,payload59(i,L[i],p.mode))for i in p.only),[str(exe),str(p.cap)],p.jobs,out)
    print(p.mode,'checked',len(checked(p.out)),'of',len(p.only))
if __name__=='__main__':main()
