"""Split the two cases with three 15-groups by a complete template on W.
K60 only. A (flat, S=16, |Z|=14) or D (S=15, |Z|=14).
Indices i*100+j where i is the original placement and j selects W."""
from cut60 import Wforms,stars
from families60 import familyA,familyD,formula
from choices import pack
from batch import solve_batch,checked
from shapes import order
from pathlib import Path
import subprocess,tempfile,argparse

def layouts(t,kind):
    assert order(t[0])==order(t[1])==15 and order(t[2])==(16 if kind=='A'else 15)
    if kind=='D':
        Z=list(range(31,45));W=list(range(45,60))
    else:
        Z=list(range(31,44))+[57];W=list(range(44,57))+[58,59]
    Q=list(Wforms(t,W))
    assert len(Q)==(66 if kind=='A'else 84)
    return Z,W,Q
def package(i,t,kind,j,sorting=True):
    M=formula(t,kind);Z,W,Q=layouts(t,kind)
    for a,b,c in [(0,z,2)for z in Z]+[(0,w,3)for w in W]+Q[j]:
        key=min(a,b),max(a,b)
        assert M.get(key,15)&(1<<c)
        M[key]=1<<c
    B=f'{i*100+j} 60 {len(M)}\n'+''.join(f'{a} {b} {v}\n'for(a,b),v in M.items())
    if sorting:return B.encode()+pack([[[(Z[x],Z[y],c)for x,y,c in T]for T in stars(14)]])
    return B.encode()+pack([])
def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=['D','A'])
    p.add_argument('out',type=Path)
    p.add_argument('--only',nargs='+',type=int,required=True)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--cap',type=int,default=450000)
    p.add_argument('--sub',nargs='+',type=int)
    p.add_argument('--plain',action='store_true')
    p.add_argument('--skip',type=Path,nargs='*',default=[])
    p.add_argument('--audit',action='store_true')
    a=p.parse_args()
    L=list(familyA() if a.kind=='A' else familyD())
    J=[(i,j)for i in a.only for j in range(len(layouts(L[i],a.kind)[2]))]
    if a.sub:J=[(i,j)for i,j in J if j in a.sub]
    good={i for f in a.skip for i in checked(f)}
    if a.audit:good.update(checked(a.out))
    J=[(i,j)for i,j in J if i*100+j not in good]
    if a.audit:
        print('remaining',len(J),J[:30]);assert not J
        return
    print('cases',len(J),flush=True)
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as out:
        exe=Path(d)/'check'
        subprocess.run(['clang++','-std=c++17','-O3','-Wall','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        solve_batch(((i*100+j,package(i,L[i],a.kind,j,not a.plain))for i,j in J),[str(exe),str(a.cap)],a.jobs,out)
    print('verified',len(checked(a.out)),'of',len(J))
if __name__=='__main__':main()
