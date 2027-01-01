"""Re-check the denials made by patchMixed.cpp.
The computations here audit the local prunings, not the DFS coverage.
Pre-filtering is only for low charts; every hit is tested by an exact injection.
Run with the working directory set to the directory containing this script.
"""
import argparse,hashlib,math,os,re,subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory

LEAN=Path('../Lean/.lake/build/bin/patchcheck')
SIZES={n*(n-1)//2+2:n for n in range(6,17)}
WANTED={(n,x,y)for n in (15,16)for x in 'UT'for y in 'UT'}

def read_direct(p):
    seen={}
    for line in p.read_text().splitlines():
        if not line.startswith("direct "):continue
        _,n,x,y,result,count,t,*s=line.split()
        k=(int(n),x,y)
        assert k in WANTED and k not in seen and result=='NO',line
        assert len(s)==22 and 0<=float(t)<float('inf')
        values=list(map(int,s))
        level=values[:16]
        assert min(values)>=0 and sum(level)==int(count)
        assert level[0]==1 and level[-1]==0
        for a,b,c in (values[16:19],values[19:22]):assert a>=b>=c
        seen[k]=(int(count),values[18],values[21])
    assert seen,p
    return seen

def decode(raw):
    assert raw.endswith(b'\n') and len(raw) in SIZES,raw
    mode=raw[:1]
    assert mode in (b'L',b'H')
    n=SIZES[len(raw)]
    if mode==b'L':assert 7<=n<=14 and b'3' not in raw
    assert not raw[1:-1].strip(b'0123')
    return mode,n

def merge(d,runs,w,partial=False):
    counts={}
    with (w/'raw').open('xb')as dst:
        for suffix in runs:
            records=read_direct(d/('direct'+suffix+'.txt'))
            assert not counts.keys()&records.keys()
            counts.update(records)
            expect=Counter()
            for k,(v,l,h)in records.items():
                expect[b'L']+=l;expect[b'H']+=h
                print(*k,'NO','nodes',v,'low',l,'high',h,flush=True)
            # The solver starts a fresh stream segment after each pair.
            with (d/('probe'+suffix)).open('rb')as src:
                for _,l,h in records.values():
                    actual=Counter()
                    for _ in range(l+h):
                        raw=src.readline()
                        actual[decode(raw)[0]]+=1
                        dst.write(raw)
                    assert actual[b'L']==l and actual[b'H']==h,(suffix,l,h,actual)
                assert src.read(1)==b'',suffix
    if not partial:assert counts.keys()==WANTED,WANTED-counts.keys()
    print('pairs',len(counts),'nodes',sum(v for v,l,h in counts.values()),
          'denied',sum(l+h for v,l,h in counts.values()),flush=True)
    env=dict(os.environ,LC_ALL='C',TMPDIR=str(w.resolve()))
    subprocess.run(['sort','-u','-o',w/'u',w/'raw'],check=True,env=env)
    return counts

def prep(w,parts):
    sizes={'L':Counter(),'H':Counter()}
    hist=[Counter()for _ in range(parts)]
    with ExitStack()as stack:
        low=stack.enter_context((w/'L').open('xb'))
        high=[stack.enter_context((w/('H%d'%i)).open('xb'))for i in range(parts)]
        prev=b'';wild=0;i=0;digest=hashlib.sha256()
        with (w/'u').open('rb')as f:
            for raw in f:
                assert raw>prev
                prev=raw;digest.update(raw)
                mode,n=decode(raw)
                sizes[mode.decode()][n]+=1
                if mode==b'H':
                    wild+=int(b'3'in raw)
                    high[i].write(raw);hist[i][n]+=1
                    i=(i+1)%parts
                else:low.write(raw)
    print('unique SHA-256',digest.hexdigest(),flush=True)
    for m,c in sizes.items():
        print('unique',m,sum(c.values()),'by size',sorted(c.items()),flush=True)
    print('H with unknown edges',wild,flush=True)
    return sizes['L'],hist

def lean(w,p,*args):
    with (w/p).open('rb')as src:
        return subprocess.run([LEAN,*args],check=True,stdin=src,stdout=subprocess.PIPE,text=True).stdout

def verify(w,spect,low,hist,jobs):
    def high(i):
        c=hist[i]
        if not c:return 0
        s=lean(w,'H%d'%i).splitlines()[-1]
        assert s=='checked %d high 0 low by size #'%sum(c.values())+str([c[j]for j in range(17)]),s
        return sum(c.values())
    def small():
        if not low:return 0
        r=subprocess.run([spect,w/'L'],check=True,stdout=subprocess.PIPE,text=True).stdout
        print(r,end='',flush=True)
        sizes={};matches=tests=codes=0
        for line in r.splitlines():
            parts=line.split()
            n=int(parts[0]);assert n not in sizes
            sizes[n]=int(parts[2]);assert int(parts[10])==651*math.comb(14,n)
            assert parts[15::2]==['codes','matches','tests']
            codes+=int(parts[16]);matches+=int(parts[18]);tests+=int(parts[20])
        assert sizes==dict(low)
        lines=lean(w,'L','catalog').splitlines()
        nb=sum(math.comb(14,n)for n in low)
        assert lines[0]=='queries %d codes %d by size #'%(sum(low.values()),codes)+str(
            [low[j]for j in range(15)])+' subsets %d'%nb,lines[0]
        assert lines[-1]=='checked interval [0,651) subsets %d matches %d tests %d'%(
            651*nb,matches,tests),lines[-1]
        print(lines[0],lines[-1],sep='\n',flush=True)
        return sum(low.values())
    with ThreadPoolExecutor(max_workers=jobs)as ex:
        ll=ex.submit(small)
        hh=list(ex.map(high,range(len(hist))))
    print('Lean program checked H',sum(hh),'L',ll.result(),flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('root',type=Path)
    parser.add_argument('--spect',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--runs',nargs='+',default=['150','151','160','161'])
    parser.add_argument('--partial',action='store_true')
    a=parser.parse_args()
    assert a.jobs>=1 and all(re.fullmatch(r'[A-Za-z0-9_]+',s)for s in a.runs)
    with TemporaryDirectory()as tmp:
        w=Path(tmp)
        merge(a.root,a.runs,w,a.partial)
        low,hist=prep(w,a.jobs*2)
        verify(w,a.spect.resolve(),low,hist,a.jobs)
    print('PARTIAL'if a.partial else 'PASS 8 pairs','local denials checked')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    main()
