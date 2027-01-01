"""Re-execute the five non-SAT tests and compare traces by depth.
CPU times and setup diagnostics are ignored. The saved row selects a proved
variant of the pruning rules, never an answer or an allowed branch.
Examples (from this directory):
  python3 -B rerunWindows.py --sample --out /tmp/example.tsv
  python3 -B rerunWindows.py --all --jobs 4 --out /tmp/all.tsv
  python3 -B rerunWindows.py --verify /tmp/all.tsv
A new output may be started with --prior files... ; --verify accepts multiple
disjoint pieces. A full family needs every one of its chart pairs.
"""
import argparse
import subprocess
import tempfile
import threading
from collections import Counter,defaultdict
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
from auditTwinMaps import tables,verify
from auditWindows import row_counts,holes,dense
from evidence59 import mixed,archive

ALL=('m15','m16','one','two','weighted')
DENSE=('SORT_FOUR','ROOT_MAP','LAZY_DOMAINS','ARC_PAIR')
MIXED=('ALLOW_LONG','PAIR_LOW','FIVE_MORE','SHOW_NODES')

def rows(f):
    if f.startswith('m'):
        n=int(f[1:]);mixed(n)
        for h in 'UT':
            for line in archive('共通色と%d列%s.txt'%(n,h)).read_text().splitlines():
                t=line.split()
                if len(t)==22 and t[0]in ('U','T')and t[1]==h:yield t
        return
    chosen=verify(tables(),archive('二色を変える写像.txt'))
    R=row_counts(archive('行と列の全照合.txt'),chosen)
    if f=='weighted':
        a=archive('二種類の十六行.tsv')
        dense(a,archive('二種類の行の候補.tsv'),R,archive('二種類の最初の分岐数.txt'))
    else:
        a=archive('共通色79と十五行.tsv'if f=='one'else'共通色78と十四行.tsv')
        holes(a,15 if f=='one'else 14,R)
    for s in a.read_text().splitlines():yield s.split()

def method(f,r):
    i,h=r[:2];t=str('UT'.index(h))
    assert r[2]=='NO'
    if f in ('m15','m16'):
        flags=MIXED+(('FULL_COLUMNS',)if f=='m16'else())
        return ('oneSide15.cpp',flags),(t,'160000000',str('UT'.index(i)))
    if f=='weighted':
        flags=DENSE+(('STRONG_FOUR',)if int(r[3])>30000 else())
        return ('denseRectangle.cpp',flags),('1200000000',t,i)
    d,k=r[3:5]
    if f=='one':
        assert d=='15'and k in ('15','7')
        extra=('FINAL_ONE','FREE_COLUMNS')if k=='7'else()
    else:
        assert (f,d)==('two','14')and k in ('1','2')
        extra=('JOINT_END',)
    return ('twoHoles.cpp',('ONLY_SHAPE='+t,)+extra),(d,k,'1','900000000',i)

def cleaned(f,r):
    if f in ('m15','m16'):return r[:5]+r[6:]
    if f=='weighted':return r[:6]+r[9:]
    return r[:8]+r[9:]

def seconds(f,r):
    return float(r[5 if f in ('m15','m16')else 8])

def collect(scope):
    data={}
    for f in scope:
        sub={}
        for t in rows(f):
            k=f,t[0],t[1]
            assert k not in sub
            sub[k]=t
        assert len(sub)==(4 if f in ('m15','m16')else 664)
        data.update(sub)
    return data

def assemble(src,flags,exe):
    subprocess.run(['clang++','-std=c++17','-O3','-Wall',*['-D'+q for q in flags],
                    src,'-o',exe],check=True)

def check(k,line,data):
    f,i,h=k
    r=line.split()
    assert r[:3]==[i,h,'NO']and 0<=seconds(f,r)<float('inf'),(k,line)
    assert cleaned(f,r)==cleaned(f,data[k]),(k,line,data[k])

def previous(paths,data):
    done=set()
    for p in paths:
        for line in p.read_text().splitlines():
            f,i,h,*_=line.split()
            k=f,i,h
            assert k in data and k not in done,k
            check(k,line.split(None,1)[1],data)
            done.add(k)
    return done

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--family',nargs='+',choices=ALL,default=ALL)
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--verify',type=Path,nargs='+')
    mode.add_argument('--all',action='store_true')
    mode.add_argument('--sample',action='store_true',help='one per family, shape flag and pruning rule')
    mode.add_argument('--shard',nargs=2,type=int,metavar=('INDEX','COUNT'))
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--prior',nargs='+',type=Path,default=[])
    ap.add_argument('--out',type=Path)
    a=ap.parse_args()
    assert a.jobs>=1 and len(a.family)==len(set(a.family))
    data=collect(a.family)
    if a.verify:
        assert not a.prior and not a.out
        done=previous(a.verify,data)
        assert done==data.keys(),('missing',len(data)-len(done))
        print('PASS combined logs',len(done),'for',a.family)
        return
    assert a.out
    done=previous(a.prior,data)
    order=sorted(data,key=lambda k: (seconds(k[0],data[k]),k))
    if a.sample:
        samples={}
        for k in order:
            f=k[0];r=data[k]
            u=method(f,r)[0],r[4]if f in ('one','two')else None
            samples.setdefault(u,k)
        order=list(samples.values())
    if a.shard:
        i,n=a.shard;assert 0<=i<n<=len(order)
        order=order[i::n]
    keys=[k for k in reversed(order)if k not in done]
    assert keys
    print('selected',len(keys),'prior',len(done),'required',len(data),flush=True)
    lock=threading.Lock()
    with a.out.open('x')as out,tempfile.TemporaryDirectory()as d,ThreadPoolExecutor(a.jobs)as pool:
        tools={u:Path(d)/str(i)for i,u in enumerate(sorted({method(k[0],data[k])[0]for k in keys}))}
        tasks=[pool.submit(assemble,*u,exe)for u,exe in tools.items()]
        for t in as_completed(tasks):t.result()
        def solve(k):
            f,i,h=k
            u,args=method(f,data[k])
            p=subprocess.run([tools[u],*args],check=True,stdout=subprocess.PIPE,text=True)
            hits=[line for line in p.stdout.splitlines()if line.split()[:2]==[i,h]]
            assert len(hits)==1,(k,hits)
            check(k,hits[0],data)
            with lock:
                print(f,hits[0],file=out,flush=True)
            return k
        tasks=[pool.submit(solve,k)for k in keys]
        try:
            for t in as_completed(tasks):
                k=t.result();done.add(k)
                if len(keys)<24 or len(done)%100==0:print('matched',k,len(done),flush=True)
        except BaseException:
            for t in tasks:t.cancel()
            raise
    assert previous(a.prior+[a.out],data)==done
    print('MATCH',len(done),'of',len(data),'for',a.family,
          'COMPLETE'if done==data.keys()else'PARTIAL')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
