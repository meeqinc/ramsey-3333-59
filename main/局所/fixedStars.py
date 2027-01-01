"""Normalise each 14-neighbourhood of a designated receiver. A star
at a member of a known monochromatic-edge-free 5-cycle. Two of its
three blocks already have two labelled members. In a complete block
of size five the remaining vertices may still be named along a cycle.
Focus on the flat B contact at n=59, or an i-contact at a solo r."""
from itertools import product,combinations
from balanced import base59
from cut60 import stars
from functools import lru_cache
from choices import pack
from more59 import missing
from pathlib import Path
from batch import solve_batch,checked
from direct59 import solver
import subprocess,tempfile,argparse

def starsWithAnchor(colors,anchor,old,free,color):
    known={j:[]for j in colors}
    for x in old:
        if x!=anchor:known[color(x,anchor)].append(x)
    out=[]
    for sizes in product(range(3,6),repeat=3):
        if sum(sizes)!=13:continue
        pos=0;partial=[]
        for c,d in zip(colors,sizes):
            fixed=known[c]
            a,b=[v for v in colors if v!=c]
            assert len(fixed)<=2
            if len(fixed)==2:
                assert color(*fixed) in (a,b)
                if color(*fixed)==b:a,b=b,a
            g=d-len(fixed)
            members=fixed+free[pos:pos+g]
            assert len(members)==d
            partial.extend((anchor,v,c)for v in members if v not in fixed)
            pos+=g
            if d==5:
                for u,v in combinations(range(5),2):
                    h=a if v-u in (1,4)else b
                    if v<len(fixed):assert color(members[u],members[v])==h
                    else:partial.append((members[u],members[v],h))
        assert pos==len(free)
        out.append(partial)
    assert len(out)==6
    return out

@lru_cache(None)
def z0():return [[(a+31,b+31,c)for a,b,c in P]for P in stars(14)]
def getW(w,buf):
    line=buf.decode().splitlines()
    t,n,r=map(int,line[0].split())
    assert n==59 and len(line)==r+1
    E={(x,y):m for x,y,m in (map(int,s.split())for s in line[1:])}
    def col(x,y):
        k=E[min(x,y),max(x,y)];assert k.bit_count()==1
        return k.bit_length()-1
    return starsWithAnchor((0,1,2),45+w,list(range(45,50)),list(range(50,59)),col)

def makeCase(i,t,w=0):
    buf=base59(i,t)
    return buf+pack([z0(),getW(w,buf)])
if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('--flag',type=int,default=9)
    p.add_argument('--anchor',type=int,default=0)
    p.add_argument('--cap',type=int,default=690000)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--only',type=int,nargs='+',required=True)
    a=p.parse_args()
    assert 0<=a.anchor<5
    L=list(missing())
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as h:
        ex=Path(d)/'w'
        solver(ex)
        solve_batch(((j,makeCase(j,L[j],a.anchor))for j in a.only),[str(ex),str(a.cap),str(a.flag)],a.jobs,h)
    print('verified',len(checked(a.out)),len(a.only))
