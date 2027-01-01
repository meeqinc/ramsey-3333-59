"""Additional disjunctions of small templates in 60-vertex cases D and F."""
from shapes import *
from families60 import familyD,encoded
from batch import solve_batch,checked
import argparse,subprocess,tempfile
from pathlib import Path

def network(V,M,seq):
    assert len(V)==len(seq) and len(V)==len(set(V)) and len(set(seq))==len(seq)
    return [(V[i],V[j],M[seq[i]][seq[j]])for i,j in combinations(range(len(V)),2)]

def group15(T,c,loc,path):
    G=make(T,c)
    order=[*path]+[v for v in range(15)if v not in path]
    return network(loc,G,order)

def wellformed(t):
    X,Y,T,(r,p,q)=t
    assert order(X)==order(Y)==order(T)==15 and len(p)==len(q)==5
    Z=list(range(31,45))+[59]
    W=list(range(45,59))+[59]
    pattern=section(make(T,2),support(T,2,r,3))
    assert len(pattern)==4
    F=[];D=[]
    for L in ['U-','T-']:
        for v in marks(L,2):
            F.append([(0,59,2)]+group15(L,2,Z,[v]))
        for seq in maps(L,3,pattern):
            D.append([(0,59,3)]+group15(L,3,W,seq))
    assert len(F)==12 and len(D)==84
    return D,F

def sortZ():
    # In either alternative, the first fourteen members of Z include the sender 31.
    # Arrange the other thirteen by colour to that point, then normalize all pentagons.
    for a,b,c in product(range(3,6),repeat=3):
        if a+b+c!=13:continue
        C=[]
        start=32
        for size,col in zip([a,b,c],[0,1,3]):
            V=list(range(start,start+size))
            start+=size
            for t in V:C.append((31,t,col))
            if size==5:
                colors=[l for l in [0,1,3]if l!=col]
                for x,y in combinations(V,2):
                    C.append((x,y,colors[0 if y-x in (1,4)else 1]))
        yield C

def pack(g):
    return (str(len(g))+'\n'+''.join(str(len(v))+'\n'+''.join(str(len(p))+'\n'+''.join(
        f'{a} {b} {c}\n'for a,b,c in p)for p in v)for v in g)).encode()

def problem(i,t,mode):
    D,F=wellformed(t)
    # F imposes a fixed order on Z, hence cannot be used with a separate sort of Z.
    if mode=='third':C=[D+F]
    elif mode=='root':C=[list(sortZ())]
    elif mode=='both':C=[D+F, list(sortZ())+[[(0,59,2)]]]
    elif mode=='onlyD':C=[D,list(sortZ())]
    elif mode=='onlyF':C=[F]
    else:raise ValueError(mode)
    return encoded(i,t,'D')+pack(C)

def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['third','root','both','onlyD','onlyF'])
    p.add_argument('output',type=Path)
    p.add_argument('--only',type=int,nargs='+',required=True)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--cap',type=int,default=900000)
    a=p.parse_args()
    L=list(familyD())
    with tempfile.TemporaryDirectory()as d,a.output.open('x')as f:
        target=Path(d)/'choice'
        subprocess.run(['clang++','-std=c++17','-O3','-Wall','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',target],check=True)
        solve_batch(((i,problem(i,L[i],a.mode))for i in a.only),[str(target),str(a.cap)],a.jobs,f)
    print(a.mode,len(checked(a.output)),'of',len(a.only))
if __name__=='__main__':main()
