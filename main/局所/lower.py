"""Compare the cost of the same three neighbourhoods in a smaller complete graph."""
from families60 import *
from batch import solve_batch
from pathlib import Path
import argparse,tempfile,subprocess,random

def marked59():
    for X,Y,t in groups():
        for T in (t,t+'-'):
            for slot in joins(X,Y,T):yield X,Y,T,slot

def payload(i,t,n):
    X,Y,T,(r,p,q)=t
    a,b=order(X),order(Y)
    lo=n-17-a-b
    s=1+a+b
    assert lo>=5
    F=instance(X,Y,T,(r,p,q),lo,n)
    D={(x,y):1<<v for(x,y),v in F.items()}
    for w in range(s+lo*2,n):D[0,w]=12
    for x in range(n):
        if x!=s:D.setdefault((min(x,s),max(x,s)),11)
    return (f'{i} {n} {len(D)}\n'+''.join(f'{x} {y} {m}\n'for(x,y),m in D.items())).encode()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('family',choices=['A','D','all'])
    p.add_argument('n',type=int)
    p.add_argument('out',type=Path)
    p.add_argument('--cap',type=int,default=500000)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--only',type=int,nargs='+')
    p.add_argument('--limit',type=int,default=36)
    a=p.parse_args()
    L=list({'A':familyA,'D':familyD,'all':marked59}[a.family]())
    if a.only:todo=a.only
    else:
        todo=list(range(len(L)))
        random.Random(3284).shuffle(todo)
        todo=todo[:a.limit]
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as f:
        target=Path(d)/'live'
        subprocess.run(['clang++','-std=c++17','-O3','-Wall','-I/opt/homebrew/include','live.cpp','/opt/homebrew/lib/libcadical.a','-o',target],check=True)
        solve_batch(((i,payload(i,L[i],a.n))for i in todo),[str(target),str(a.cap)],a.jobs,f)
    print('done',a.family,a.n,len(todo))
if __name__=='__main__':main()
