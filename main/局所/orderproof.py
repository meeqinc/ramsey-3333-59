"""Sorting tests for the still-unnamed groups of a marked formula."""
from lower import payload
from batch import solve_batch,checked,make,gather
from more59 import missing
from families60 import familyD
from shapes import order
from itertools import product,combinations
from pathlib import Path
import subprocess,tempfile,argparse

def gen(kind):
    return list(missing())if kind=='four'else list(familyD())if kind=='five'else gather(kind)
def base(i,t,kind):
    return payload(i,t,59) if kind in ('four','five') else make(i,t,kind)
def arrange(i,t,kind,mode):
    lines=base(i,t,kind).decode().splitlines()
    _,n,k=map(int,lines[0].split())
    M={(a,b):m for a,b,m in (map(int,L.split())for L in lines[1:])}
    assert len(M)==k
    X,Y,T,(r,p,q)=t
    a,b=order(X),order(Y)
    s=1+a+b
    lw=order(T)-1-len(p)-len(q)
    w=s+(14 if kind=='D'else n-17-a-b)
    end=2*w-s
    def get(x,y):return M.get((min(x,y),max(x,y)),15)
    extra=[]
    def sort(pivot,L,palette,bound=None):
        assert pivot not in L
        # Generate only when the underlying formula is invariant under adjacent transpositions
        for x,y in zip(L,L[1:]):
            assert all(get(x,t)==get(y,t)for t in range(n)if t!=x and t!=y)
        for x in L:assert all(c in palette or (pivot!=0 and get(0,x)==get(0,pivot)==1<<c) for c in range(4)if get(x,pivot)>>c&1)
        for x,y in combinations(L,2):
            for u,c in enumerate(palette):
                for d in palette[:u]:extra.append(((pivot,x,c),(pivot,y,d)))
        if not bound:return
        # neighbours of the pivot inside one tricoloured group have size <=5
        assert len(palette)==3 and bound==5
        h=next(iter(set(range(4))-set(palette)))
        for x in list(L)+[pivot]:assert get(0,x)==1<<h
        for j,x in enumerate(L):
            for u,c in enumerate(palette):
                if j>=bound*(u+1) or len(L)-j>bound*(3-u):
                    extra.append(((pivot,x,c),))
                if j+bound<len(L):
                    extra.append(((pivot,x,c),(pivot,L[j+bound],c)))
    if 'e'in mode:sort(0,range(end,n),(2,3))
    if 'z'in mode:sort(s,range(s+1,w),(0,1,3),5)
    if 'w'in mode:sort(w,range(w+lw,end),(0,1,2),5)
    if 'Z'in mode:sort(1+p[0],range(s+1,w),range(4))
    if 'W'in mode:sort(s,range(w+lw,end),(0,1,3))
    H=list(range(n))
    if 'c'in mode:
        main=[0,s]+[1+x for x in p]+[1+a+y for y in q]+list(range(w,w+lw))
        H=main+[i for i in range(n)if i not in main]
    elif 'r'in mode:H=H[::-1]
    assert sorted(H)==list(range(n));F=[H.index(i)for i in range(n)]
    return (lines[0]+'\n'+''.join(f'{F[x]} {F[y]} {m}\n'for(x,y),m in M.items())+str(len(extra))+'\n'+''.join(str(len(C))+' '+ ' '.join(f'{F[x]} {F[y]} {c}'for x,y,c in C)+'\n'for C in extra)).encode()

if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=('A','D','four','five'))
    p.add_argument('mode')
    p.add_argument('output',type=Path)
    p.add_argument('--only',nargs='+',type=int,required=True)
    p.add_argument('--cap',type=int,default=650000)
    p.add_argument('--jobs',type=int,default=2)
    a=p.parse_args()
    L=gen(a.kind)
    with tempfile.TemporaryDirectory()as d,a.output.open('x')as out:
        exe=Path(d)/'check'
        subprocess.run(['clang++','-std=c++17','-Wall','-O3','-I/opt/homebrew/include','orderproof.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        solve_batch(((i,arrange(i,L[i],a.kind,a.mode))for i in a.only),[str(exe),str(a.cap)],a.jobs,out)
    print(a.kind,a.mode,len(checked(a.output)),len(a.only))
