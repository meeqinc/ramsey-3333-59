"""Regenerate binary LRAT traces on demand. Each solver's stdout goes
straight to the proved Lean positive RUP checker, without an intermediate
LRAT file. This checks the proofs of the selected CNFs, not coverage.
No successful line is inferred from the historical statistics.
"""
from pathlib import Path
from collections import Counter,defaultdict
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
from subprocess import Popen,run,PIPE
from zipfile import ZipFile
from time import monotonic
from hashlib import sha256
import sys, argparse,contextlib,io,json
import cutrecords,cut59record
from evidence59 import archive,logs
from contactRecord import Atlas
from contactAtlas import generate

tools={'live':(0,'certify'),'choice':(1,'certify_choices'),'direct59':(2,'certify_compact')}
sixty={'S':'十六から十六あり','E':'十六から十六なし','X':'十五から十六あり','D':'十五から十六なし'}
def manifest(tag,tmp,spec):
    if tag=='p':
        if spec:return tmp/'contacts-partial.txt'
        return archive('一色十六の排除.tsv')
    if tag.startswith('60'):
        return Path('検査記録')/('60'+sixty[tag[2:]]+'.tsv')
    if spec and tag=='4':
        file=tmp/'four'
        with contextlib.redirect_stdout(io.StringIO()):
            cut59record.export('4',[m+'='+str(tmp/(name+'.tsv'))for m,L in spec['4'].items()for name in L],file,True)
        return file
    return archive(logs[tag])
def records(tag,file):
    for line in file.read_text().splitlines():
        if tag=='p':
            k,w,i,c,z,p,e,n,h=line.split()
            m=k+'-'+w
        else:
            b,m,j,i,c,z,p,h=line.split()
            assert b==(tag[2:]if tag.startswith('60')else tag)
        yield tag,m,int(i),h,int(z),int(p)
def restore(row,A):
    tag,m,i,h,_,_=row
    if tag=='p':
        k,w=map(int,m.split('-'))
        eng,data='direct59',A.data(k,w,i)
    elif tag.startswith('60'):
        eng,data=cutrecords.inputs(tag[2:],m,i)
    else:
        eng,data=cut59record.inputs(tag,m,i)
    assert sha256(data).hexdigest()==h
    assert int(data.split(maxsplit=1)[0])==i
    return eng,data
def compile_tools(d):
    for mode,g in tools.values():
        run(['clang++','-std=c++17','-O3','-I/opt/homebrew/include',g+'.cpp','/opt/homebrew/lib/libcadical.a','-o',d/g],check=True)

def proof(row,eng,data,tmp,exe):
    tag,m,i,h,size,adds=row
    mode,gen=tools[eng]
    with TemporaryDirectory(dir=tmp)as root:
        f=Path(root)/'graph'
        f.write_bytes(data+(b'0\n'if mode==0 else b''))
        t=monotonic()
        with f.open('rb')as source,Popen([tmp/gen],stdin=source,stdout=PIPE)as solver:
            with Popen([exe,str(mode),f],stdin=solver.stdout,stdout=PIPE)as checker:
                solver.stdout.close()
                result=checker.communicate()[0]
                assert checker.returncode==0,(tag,m,i,h,result)
            assert solver.wait()==0,(tag,m,i,h)
        v=result.split()
        assert len(v)==5 and v[0]==b'PASS'and int(v[1])==i,(row,v)
        a,b,c=map(int,v[2:])
        assert min(a,b,c)>0
        return (tag,m,i,h,eng,'PASS',a,b,c,int((b,c)==(size,adds)),round(monotonic()-t,3))

def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('families',nargs='+',choices=[*logs,'p',*['60'+s for s in sixty]])
    p.add_argument('--snapshot',type=Path)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--exe',type=Path,default=Path('../Lean/.lake/build/bin/livecheck'))
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--sample',type=int,help='choose this many shortest recorded proofs per encoding')
    p.add_argument('--only',type=int,nargs='+')
    p.add_argument('--shard',type=int,nargs=2)
    p.add_argument('--skip',type=Path,nargs='*',default=[])
    x=p.parse_args()
    assert x.jobs>0 and (x.sample is None or x.sample>0)
    assert len(set(x.families))==len(x.families)
    with TemporaryDirectory()as d:
        tmp=Path(d);spec=A=None
        if x.snapshot:
            print('INCOMPLETE snapshot',x.snapshot)
            with ZipFile(x.snapshot)as z:
                for name in z.namelist():
                    assert Path(name).name==name and name not in ('','.','..')
                    with (tmp/name).open('xb')as f:f.write(z.read(name))
            spec=json.loads((tmp/'encoding.json').read_text())
        rows=[a for tag in x.families for a in records(tag,manifest(tag,tmp,spec))]
        if 'p'in x.families:
            if not spec:(tmp/'contacts.dat').write_bytes(b''.join(generate()))
            A=Atlas(tmp/'contacts.dat',True)
        assert len(rows)==len({r[:4] for r in rows})
        if x.only:rows=[r for r in rows if r[2]in x.only]
        if x.sample:
            groups=defaultdict(list)
            for r in rows:groups[r[:2]].append(r)
            rows=[r for g in groups.values()for r in sorted(g,key=lambda v:v[4])[:x.sample]]
        if x.shard:
            i,j=x.shard
            assert 0<=i<j
            rows=rows[i::j]
        skip=set()
        for f in x.skip:
            for s in f.read_text().splitlines():
                b,m,k,h,eng,st,n,z,c,u,t=s.split()
                assert st=='PASS' and min(map(int,(n,z,c)))>0
                skip.add((b,m,int(k),h))
        rows=[r for r in rows if r[:4]not in skip]
        assert rows
        print('selected',len(rows),'bytes in original run',sum(v[4]for v in rows),flush=True)
        compile_tools(tmp)
        # Reconstruct inputs sequentially. Multiple threads may consume
        # the proof streams. Do not keep a large batch in memory.
        with x.out.open('x')as log,ThreadPoolExecutor(x.jobs)as pool:
            n=0;byte=0;add=0;same=0
            for j in range(0,len(rows),x.jobs*5):
                tasks=[pool.submit(proof,r,*restore(r,A),tmp,x.exe)for r in rows[j:j+x.jobs*5]]
                for f in tasks:
                    result=f.result()
                    print(*result,file=log,flush=True)
                    n+=1;byte+=result[7];add+=result[8];same+=result[9]
                    if n%100==0:print('checked',n,flush=True)
        print('PASS',n,'bytes',byte,'additions',add,'same statistics',same)
if __name__=='__main__':main()
