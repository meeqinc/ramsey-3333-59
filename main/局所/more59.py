"""The remaining cases for a 59-vertex graph with a mark, all three sizes 15."""
from lower import payload
from shapes import joins
from itertools import product

def missing():
    # Canonical names, including distinct types. The first two letters are equal
    # ordered by the same convention as in proofs.groups().
    for X,Y,T in product(('U-','T-'),repeat=3):
        if X[0]<Y[0]:continue
        for slot in joins(X,Y,T):
            if len(slot[1])+len(slot[2])==9:yield X,Y,T,slot

def main():
    from batch import solve_batch,checked
    from swap import allswaps
    from families60 import familyD
    import argparse,subprocess,random,tempfile
    from pathlib import Path
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=('five','four'))
    p.add_argument('table',type=Path)
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--cap',type=int,default=460000)
    p.add_argument('--limit',type=int)
    p.add_argument('--skip',type=Path,nargs='*',default=[])
    p.add_argument('--only',type=int,nargs='+')
    p.add_argument('--audit',action='store_true')
    a=p.parse_args()
    assert __debug__
    L=list(missing()if a.kind=='four'else familyD())
    A=allswaps(L)
    done=set()
    for f in a.skip:done.update(checked(f))
    if a.audit:done.update(checked(a.table))
    todo=[i for i,j in enumerate(A)if i<=j and i not in done and j not in done]
    print(a.kind,len(L),'needed',sum(i<=j for i,j in enumerate(A)),'remaining',len(todo),flush=True)
    if a.audit:
        assert not todo
        return
    random.Random(63751).shuffle(todo)
    if a.only:todo=a.only
    if a.limit:todo=todo[:a.limit]
    with tempfile.TemporaryDirectory()as d,a.table.open('x')as out:
        target=Path(d)/'verify'
        subprocess.run(['clang++','-std=c++17','-O3','-Wall','-I/opt/homebrew/include','live.cpp','/opt/homebrew/lib/libcadical.a','-o',target],check=True)
        solve_batch(((i,payload(i,L[i],59))for i in todo),[str(target),str(a.cap)],a.jobs,out)
    print('verified',len(checked(a.table)),'of',len(todo),flush=True)
if __name__=='__main__':main()
