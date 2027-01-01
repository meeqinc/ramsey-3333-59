"""After the cuts with full sender are excluded, every x in a
16-neighbourhood of r has degree >=15 in its own colour.
Consequently its own-colour neighbours in every other neighbourhood
of r form a 4-vertex path or a pentagon. Use the known Y only."""
from orderproof import gen,base
from choices import pack
from universal import guardtypes
from shapes import make,order
from batch import solve_batch,checked
from pathlib import Path
from families60 import encoded
import tempfile,subprocess,argparse

def needed(X,Y,b):
    N=make(Y,1-b)
    for i in range(order(X)):
        groups=[]
        for S in guardtypes(N,order(Y),b):
            cells=[(i+1,1+order(X)+j,b)if b==0 else(1+j,1+order(Y)+i,b)for j in S]
            groups.append(cells)
        yield groups

def extra(i,t,n):
    X,Y,T,(r,p,q)=t
    assert order(X)==16
    B=list(needed(X,Y,0))
    if order(Y)==16:B+=list(needed(Y,X,1))
    return (base(i,t,'A')if n==59 else encoded(i,t,'A'))+pack(B)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,choices=(59,60))
    p.add_argument('out',type=Path)
    p.add_argument('--only',type=int,nargs='+',required=True)
    p.add_argument('--cap',type=int,default=1000000)
    p.add_argument('--jobs',type=int,default=1)
    a=p.parse_args()
    L=gen('A')
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as out:
        exe=Path(d)/'check'
        subprocess.run(['clang++','-std=c++17','-O3','-Wall','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        solve_batch(((i,extra(i,L[i],a.n))for i in a.only),[str(exe),str(a.cap)],a.jobs,out)
    print('proved',len(checked(a.out)),'of',len(a.only))
