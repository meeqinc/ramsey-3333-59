"""Finish a proof run by fixing the third template in slow branches."""
import sys,tempfile,time
from pathlib import Path
from subprocess import run
from batch import checked,solve_batch
from extra import cases,extra,data
from proofs import inp
def supplement(i,t):
    if i<272:
        yield 100*i,inp(100*i,t)
    else:
        for j,(_,_,M)in enumerate(extra(t)):
            yield 100*i+j,data(100*i+j,M)
def select(f):
    L=list(cases())
    assert len(L)==2550 and all((len(t[0])==2)==(i>=272) for i,t in enumerate(L))
    done=checked(f)
    for i,t in enumerate(L):
        if i not in done:yield from supplement(i,t)
def main():
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('primary',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--cap',type=int,default=5000000)
    p.add_argument('--jobs',type=int,default=12)
    p.add_argument('--skip',type=Path,nargs='*',default=[])
    p.add_argument('--audit',action='store_true')
    a=p.parse_args()
    assert __debug__
    assert {int(k.split()[0])for k in a.primary.read_text().splitlines()}==set(range(2550))
    done={}
    for f in a.skip:done.update(checked(f))
    if a.audit:
        expected={i for i,w in select(a.primary)}
        done.update(checked(a.output))
        assert set(done)==expected
        u=checked(a.primary)
        for group in [u,done]:
            print('checked',len(group),'conflicts',sum(int(v.split()[2])for v in group.values()),
                'bytes',sum(int(v.split()[3])for v in group.values()),
                'additions',sum(int(v.split()[4])for v in group.values()))
        print('PASS 2550; unsplit',len(u),'split or retried',2550-len(u),'supplement',len(expected))
        return
    start=time.time()
    with tempfile.TemporaryDirectory()as d,a.output.open('x')as out:
        target=Path(d)/'verify'
        run(['clang++','-std=c++17','-O3','-Wall','-I/opt/homebrew/include','live.cpp','/opt/homebrew/lib/libcadical.a','-o',target],check=True)
        todo=[(i,w)for i,w in select(a.primary)if i not in done]
        print('needed',len(todo),'jobs',a.jobs,flush=True)
        solve_batch(todo,[str(target),str(a.cap)],a.jobs,out)
    print('supplement verified',len(checked(a.output)),'of',len(todo),'time',round(time.time()-start,2),flush=True)
if __name__=='__main__':main()
