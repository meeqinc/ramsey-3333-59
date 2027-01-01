"""Checked batches for the 61 and 60 vertex marked cases. Logs can be merged by case id."""
import argparse,subprocess,queue,sys,tempfile,time,random
from collections import Counter
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
from proofs import cases,inp
from families60 import familyA,familyD,encoded

def solve_batch(B,cmd,jobs,path,*,allow_local=False):
    todo=queue.Queue()
    for t in B:todo.put(t)
    def worker():
        with subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE)as p:
            try:
                while True:
                    try:i,payload=todo.get_nowait()
                    except queue.Empty:break
                    p.stdin.write(payload);p.stdin.flush()
                    s=p.stdout.readline().decode().strip()
                    if not s:raise RuntimeError(('unexpected solver stop',i,p.wait()))
                    a,result,c,sz,steps,solve,done=s.split()
                    assert int(a)==i and ((result in ('0','20') and (result=='0'or int(steps)>0)) or (allow_local and result=='10'))
                    path.write(s+'\n');path.flush()
            finally:
                p.stdin.close()
            if p.wait():raise RuntimeError(p.returncode)
    with ThreadPoolExecutor(jobs)as pool:
        for w in as_completed([pool.submit(worker)for i in range(jobs)]):w.result()

def gather(k):
    return list({'61':cases,'A':familyA,'D':familyD}[k]())
def make(i,t,k):
    if k=='61':return inp(i,t)
    if k=='A':
        # Stronger common 59-vertex formula. It covers A on 60 by deleting
        # one vertex outside the three prescribed neighbourhoods.
        from lower import payload
        return payload(i,t,59)
    return encoded(i,t,k)
def checked(file):
    R={}
    for s in file.read_text().splitlines():
        a,result,c,sz,steps,solve,done=s.split()
        assert int(a)not in R and result in ('0','20')
        if result=='20':
            assert int(sz)>0 and int(steps)>0
            R[int(a)]=s
    return R
def main():
    if not __debug__:raise RuntimeError('requires assertions')
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=['61','A','D'])
    p.add_argument('output',type=Path)
    p.add_argument('--skip',type=Path,nargs='*',default=[])
    p.add_argument('--cap',type=int,default=1000000)
    p.add_argument('--jobs',type=int,default=12)
    p.add_argument('--seed',type=int)
    p.add_argument('--only',type=int,nargs='+')
    p.add_argument('--limit',type=int)
    p.add_argument('--shuffle',action='store_true')
    p.add_argument('--merge',action='store_true')
    p.add_argument('--all-orders',action='store_true',help='also solve reversed equally sized, equally typed pairs')
    a=p.parse_args()
    K=a.kind
    cases0=gather(K)
    assert len(cases0)=={'61':2550,'A':7006,'D':11280}[K]
    done={}
    for f in a.skip:done.update(checked(f))
    todo=[i for i in range(len(cases0))if i not in done and (not a.only or i in a.only)]
    if K!='61' and not a.all_orders and not a.only:
        from swap import allswaps
        reverse=allswaps(cases0)
        todo=[i for i in todo if reverse[i] not in done and i<=reverse[i]]
    if a.shuffle:random.Random(3284).shuffle(todo)
    if a.limit:todo=todo[:a.limit]
    print(K,'n',{'A':59,'D':60,'61':61}[K],'checked',len(done),'remaining in this run',len(todo),flush=True)
    if a.merge:
        assert not todo and not a.only and not a.limit
        with a.output.open('x')as f:
            for i in sorted(done):print(done[i],file=f)
        return
    start=time.time()
    with tempfile.TemporaryDirectory()as d,a.output.open('x')as out:
        target=Path(d)/'verify'
        subprocess.run(['clang++','-std=c++17','-O3','-Wall','-I/opt/homebrew/include','live.cpp','/opt/homebrew/lib/libcadical.a','-o',target],check=True)
        cmd=[str(target),str(a.cap)]
        if a.seed!=None:cmd.append(str(a.seed))
        solve_batch(((i,make(i,cases0[i],K))for i in todo),cmd,a.jobs,out)
    print(K,'PASS',len(checked(a.output)),'of',len(todo),'time',round(time.time()-start,2),flush=True)
if __name__=='__main__':main()
